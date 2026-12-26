import Grid.WriterRunDirectory
import Grid.WriterRunRecord

/-! The shared two-pass executable controller. It first counts terms
from the source tags, emits the directory, and replays the source with
an ordinary bit receiver. The source accepts a description of the
receiver's live words, which are charged during its local computations. -/
namespace Grid.WriterRun.Book
open Grid.Complexity.Stream Grid.CircuitRun Program

abbrev Replay (w : ℕ) := (σ : Type) →
  (σ → List (Word w)) → (σ → Record → Program w (Option σ)) → σ → Program w (Option σ)

abbrev Replays {w : ℕ} (source : Replay w) (xs : List Record) :=
  ∀ (σ : Type) (keep : σ → List (Word w)) (next : σ → Record → Program w (Option σ)) (s : σ),
    (source σ keep next s).value = xs.foldlM (fun u r => (next u r).value) s

abbrev Fits {w : ℕ} (source : Replay w) (fixed : ℕ) :=
  ∀ (σ : Type) (keep : σ → List (Word w)) (next : σ → Record → Program w (Option σ))
    (s : σ) (k c : ℕ), (∀ s, (keep s).length ≤ k) → (∀ s r, Within (next s r) c) →
    Within (source σ keep next s) ((fixed+2*k)*w+c+fixed)

structure Header (w : ℕ) where
  n : Word w
  terms : Word w
  bound : Word w
  coords : ℕ
  refs : ℕ

def Header.words {w : ℕ} (h : Header w) : List (Word w) :=
  [h.n,h.terms,h.bound,RegLocal.word w h.coords, RegLocal.word w h.refs]

def layout {w : ℕ} (n terms : Word w) : Program w (Option (Header w)) :=
  save [n,terms] <|
    bindOption (ALU.add n terms) (fun nt =>
      bindOption (ALU.add nt (RegLocal.word w 3)) (fun B =>
        bindOption (save [B] (ALU.add B (RegLocal.word w 2))) (fun b =>
          ((save [B,b] (Directory.measure n.value)).thenDo (fun cw =>
            (save [B,RegLocal.word w cw] (Directory.measure b.value)).thenDo (fun rw =>
              .done (some ⟨n,terms,B,max 1 cw,rw⟩)))))))

theorem layout_value {w : ℕ} (n terms : Word w) (h : n.value+terms.value+5 < 2^w) :
    (layout n terms).value =
      some ⟨n,terms,Word.ofNat w (RowBridge.printedBound n.value terms.value),
        RowBridge.headerWidth n.value,RowBridge.refWidth (RowBridge.printedBound n.value terms.value)⟩ := by
  have h₁ : n.value+terms.value < 2^w := by omega
  have h₂ : n.value+terms.value+3 < 2^w := by omega
  have h₃ : 3 < 2^w := by omega
  have h₄ : 2 < 2^w := by omega
  have ha : (Word.ofNat w (n.value+terms.value)).value+(RegLocal.word w 3).value < 2^w := by
    rw [Word.ofNat_value h₁,RegLocal.word_value h₃]
    exact h₂
  have hb : (Word.ofNat w (n.value+terms.value+3)).value+(RegLocal.word w 2).value < 2^w := by
    rw [Word.ofNat_value h₂,RegLocal.word_value h₄]
    omega
  simp only [layout,value_save,value_then,value_bindOption, ALU.add_value,
    Word.add_exact _ _ h₁,Word.add_exact _ _ ha,Word.add_exact _ _ hb,Option.some_bind,
    Word.ofNat_value h₁,Word.ofNat_value h₂,RegLocal.word_value h₃,RegLocal.word_value h₄,
    Word.ofNat_value (show n.value+terms.value+3+2 < 2^w by omega),
    Directory.measure_value _ n.fits,Directory.measure_value _ (show n.value+terms.value+3+2 < 2^w by omega)]
  rfl

theorem layout_within {w : ℕ} (n terms : Word w) : Within (layout n terms) (7*w+1) := by
  apply widen (save_within [n,terms] (c:=5*w+1) ?_)
  · simp
    omega
  apply bindOption_within
  · exact widen (ALU.add_within _ _) (by omega)
  · intro nt _
    apply bindOption_within
    · exact widen (ALU.add_within nt _) (by omega)
    · intro B _
      apply bindOption_within
      · apply widen (save_within [_] (ALU.add_within _ _))
        simp
        omega
      · intro b _
        apply then_within
        · apply widen (save_within [B,b] (Directory.measure_within n.value))
          simp
          omega
        · apply then_within
          · apply widen (save_within _ (Directory.measure_within b.value))
            simp
            omega
          · exact widen (done_within _) (Nat.zero_le _)

def count {w : ℕ} (source : Replay w) : Program w (Option (Word w)) :=
  source _ (fun seen => [seen]) Record.count (RegLocal.word w 0)

private theorem foldCount {w : ℕ} (xs : List Record) (s : Word w)
    (h : s.value+(xs.bind rawRecord).length < 2^w) :
    xs.foldlM (fun u r => (Record.count u r).value) s =
      some (Word.ofNat w (s.value+(xs.bind rawRecord).length)) := by
  induction xs generalizing s with
  | nil => simp [Word.ofNat_back]
  | cons r rs ih =>
    simp only [List.cons_bind,List.length_append] at h ⊢
    have hp : countRecord s.value r < 2^w := by unfold countRecord; omega
    simp only [List.foldlM_cons,Record.count_value _ _ hp,Bind.bind,Option.some_bind]
    rw [ih _ (by rw [Word.ofNat_value hp, countRecord]; omega),Word.ofNat_value hp,countRecord,Nat.add_assoc]

theorem count_value {w : ℕ} (source : Replay w) (xs : List Record) (hs : Replays source xs)
    (h : (xs.bind rawRecord).length < 2^w) :
    (count source).value = some (Word.ofNat w (xs.bind rawRecord).length) := by
  have hz : (RegLocal.word w 0).value = 0 := RegLocal.word_value (Nat.two_pow_pos w)
  have hh : (RegLocal.word w 0).value+(xs.bind rawRecord).length < 2^w := by rwa [hz,zero_add]
  rw [count,hs,foldCount _ _ hh,hz,zero_add]

def run {σ : Type} {w : ℕ} (source : Replay w) (n : Word w) (put : Put σ) (s : σ) :
    Program w (Option σ) :=
  bindOption (save [n] (count source)) (fun terms =>
    bindOption (layout n terms) (fun h =>
      bindOption (save h.words (Directory.send put h.bound.value h.terms.value h.n.value h.coords s h.n.fits))
        (fun s => save h.words (source _ (fun _ => []) (Record.put put h.n.value h.bound.value) s))))

private theorem foldPrint {σ : Type} {w : ℕ} (put : Put σ) (n B : ℕ) (xs : List Record) (s : σ)
    (hf : ∀ r ∈ xs, ∀ i, r.2 i < 2^w) (h : ∀ r ∈ xs, fitsStack w r) :
    xs.foldlM (fun s r => (@Record.put σ w put n B s r).value) s =
      some (xs.foldl (WriterRun.putRecord put n B) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons r t ih =>
    simp only [List.foldlM_cons,Record.put_value _ _ _ _ _ (hf r (by simp)) (h r (by simp)),
      Bind.bind,Option.some_bind,List.foldl_cons,ih _ (fun j hj => hf j (by simp [hj]))
        (fun j hj => h j (by simp [hj]))]

theorem run_value {σ : Type} {w : ℕ} (source : Replay w) (n : Word w) (put : Put σ) (s : σ)
    (xs : List Record) (hs : Replays source xs)
    (hw : n.value+(xs.bind rawRecord).length+5 < 2^w)
    (hf : ∀ r ∈ xs, ∀ i, r.2 i < 2^w) (h : ∀ r ∈ xs, fitsStack w r) :
    (run source n put s).value =
      WriterRun.writeBook (fun σ next s => (source σ (fun _ => []) (fun s r => .done (next s r)) s).value)
        n.value put s := by
  have H := count_value source xs hs (by omega : (xs.bind rawRecord).length < 2^w)
  let t := (xs.bind rawRecord).length
  have ht : t < 2^w := by dsimp [t]; omega
  have hb : RowBridge.printedBound n.value t < 2^w := by
    dsimp [RowBridge.printedBound,t]
    omega
  have hr : Replays (w := w) source xs := hs
  simp only [run,value_bindOption,value_save,H,Option.some_bind,layout_value n (Word.ofNat w t)
    (by simpa only [Word.ofNat_value ht] using hw),Word.ofNat_value ht,Word.ofNat_value hb,
    Directory.send_value,hs,foldPrint put n.value (RowBridge.printedBound n.value t) xs _ hf h]
  symm
  unfold WriterRun.writeBook
  have hc := count_spec (fun σ next s => (source σ (fun _ => []) (fun s r => .done (next s r)) s).value)
    xs (fun σ next s => hr σ (fun _ => []) (fun s r => .done (next s r)) s) 0
  simp only [hr,value,zero_add] at hc
  simp only [value,Bind.bind,hc,Option.some_bind]
  have he (ls : List Record) (s : σ) :
      ls.foldlM (fun s r => some (WriterRun.putRecord put n.value (RowBridge.printedBound n.value t) s r)) s =
        some (ls.foldl (WriterRun.putRecord put n.value (RowBridge.printedBound n.value t)) s) := by
    induction ls generalizing s with
    | nil => rfl
    | cons _ _ ih => exact ih _
  exact he xs _

theorem run_within {σ : Type} {w : ℕ} (source : Replay w) (n : Word w) (put : Put σ) (s : σ)
    (xs : List Record) (hs : Replays source xs) (c : ℕ) (hb : Fits source c)
    (hw : n.value+(xs.bind rawRecord).length+5 < 2^w) :
    Within (run source n put s) ((c+54)*w+c+3) := by
  have hwpos : 1 ≤ w := by
    by_contra hn
    have he : w = 0 := by omega
    simp [he] at hw
  apply bindOption_within
  · apply widen (save_within [n] (hb (Word w) (fun seen => [seen]) Record.count (RegLocal.word w 0)
        1 (2*w+1) (by simp) Record.count_within))
    simp [Nat.add_mul]
    omega
  · intro terms ht
    have ht' : (count source).value = some terms := ht
    rw [count_value source xs hs (by omega)] at ht'
    have he := Option.some.inj ht'
    subst terms
    let T := (xs.bind rawRecord).length
    let B := RowBridge.printedBound n.value T
    have ht : T < 2^w := by dsimp [T]; omega
    have hB : B+2 < 2^w := by dsimp [B,T,RowBridge.printedBound]; omega
    have hl := layout_value n (Word.ofNat w T) (by rw [Word.ofNat_value ht]; exact hw)
    have H₁ : RowBridge.headerWidth n.value ≤ w := by
      simp [RowBridge.headerWidth_eq,ScanDigits.width,hwpos,Nat.size_le.mpr n.fits]
    have H₂ : RowBridge.refWidth B ≤ w := by
      simp [RowBridge.refWidth_eq,BookTape.referenceWidth,Nat.size_le.mpr hB]
    apply bindOption_within
    · apply widen (layout_within _ _)
      simp [Nat.add_mul]
      have hn := Nat.zero_le (c*w)
      omega
    · intro h hh
      rw [hl] at hh
      obtain rfl := Option.some.inj hh
      apply bindOption_within
      · apply widen (save_within _ (Directory.send_within put _ _ _ _ _ _ H₁))
        simp [Header.words,Nat.add_mul]
        have hn := Nat.zero_le (c*w)
        omega
      · intro t _
        have hBW : B < 2^w := by omega
        have he : (Word.ofNat w B).value = B := Word.ofNat_value hBW
        simp only [Word.ofNat_value ht, he]
        apply widen (save_within _ (hb σ (fun _ => []) (Record.put put n.value B) t 0 (46*w+1)
          (by simp) (fun u r => Record.put_within put n.value B u r H₂)))
        simp [Header.words,Nat.add_mul]
        omega

end Grid.WriterRun.Book
