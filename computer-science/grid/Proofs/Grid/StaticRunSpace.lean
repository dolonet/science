import Grid.StaticRunDepth

/-! Simultaneous words for the retained root environment, the rebuilt
local environment, the controller and its reversed traversal stack.
Program syntax is fixed read-only data. Port work belongs to its
particular reader or consultation action. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch
variable {a b d B m t : ℕ}

def envBits (B : ℕ) (u : Env a b m t) := Grid.Scan.bitsOf (bitsPerWord B) u.values

theorem envBits_layout (u : Env a b m t) (hm : m ≤ B) (ht : t ≤ B) :
    (envBits B u).length = (a+b)*bitsPerWord B ∧
      Grid.Scan.readWords (bitsPerWord B) (envBits B u) (a+b) = u.values := by
  refine ⟨?_,?_⟩
  · unfold envBits Grid.Scan.bitsOf
    rw [ScanDigits.join_length_uniform _ (bitsPerWord B),List.length_map,u.values_length]
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact ScanDigits.encode_length _ _
  · rw [← u.values_length]
    exact Grid.Scan.roundtrip _ _ (fun i hi => (u.values_lt hm ht i hi).trans
      ((show B ≤ 4*B+7 by omega).trans_lt (Nat.lt_size_self _)))

def walkBits (r : Stack B) := Grid.Scan.bitsOf (bitsPerWord B) (r.reverse.map markWord)

theorem walkBits_layout (r : Stack B) :
    (walkBits r).length = r.length*bitsPerWord B ∧
      Grid.Scan.readWords (bitsPerWord B) (walkBits r) r.length = r.reverse.map markWord := by
  refine ⟨?_,?_⟩
  · unfold walkBits Grid.Scan.bitsOf
    rw [ScanDigits.join_length_uniform _ (bitsPerWord B),List.length_map,List.length_map,List.length_reverse]
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact ScanDigits.encode_length _ _
  · have H : (r.reverse.map markWord).length = r.length := by simp
    rw [← H]
    exact Grid.Scan.roundtrip _ _ (by
      intro i hi
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
      exact (mark_bound k).trans_lt (Nat.lt_size_self _))

def frameWords (q : Focus m t) := 2*names q + 3*height q.script + 1

def locationFrame (B : ℕ) (q r : Focus m t) (s : Stack B) :=
  envBits B q.env ++ envBits B r.env ++ pack (.enter s) ++ walkBits s

theorem locationFrame_bound (A : Input B d m t) (q r : Focus m t) (s : Stack B)
    (h : locate A q s = some r) :
    (locationFrame B q r s).length ≤ frameWords q * bitsPerWord B := by
  obtain ⟨hn,hg⟩ := locate_names A q s r h
  have hs : s.length ≤ height q.script := by omega
  have hcount : names q+names r+(s.length+1)+s.length ≤ frameWords q := by unfold frameWords; omega
  simp only [locationFrame,List.length_append,(envBits_layout q.env A.cells A.terms).1,
    (envBits_layout r.env A.cells A.terms).1,(pack_spec (.enter s)).1,depth,(walkBits_layout s).1]
  change names q*bitsPerWord B + names r*bitsPerWord B + (s.length+1)*bitsPerWord B +
    s.length*bitsPerWord B ≤ frameWords q*bitsPerWord B
  simp only [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ hcount

theorem bitsPerWord_log (B M : ℕ) (h : B ≤ M) : bitsPerWord B ≤ 3*(M+2).size := by
  have hb : bitsPerWord B ≤ bitsPerWord M := Nat.size_le_size (by omega)
  apply hb.trans
  apply Nat.size_le.mpr
  rw [mul_comm 3,pow_mul]
  have hx := Nat.lt_size_self (M+2)
  have hs : 4 ≤ (2^(M+2).size)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ 2^(M+2).size) 2
  rw [pow_succ]
  exact lt_of_lt_of_le (by omega : 4*M+7 < 4*2^(M+2).size) (Nat.mul_le_mul_right _ hs)

theorem locationFrame_log (A : Input B d m t) (q r : Focus m t) (s : Stack B)
    (h : locate A q s = some r) (hB : B ≤ A.bits.length) :
    (locationFrame B q r s).length ≤ (3*frameWords q)*(A.bits.length+2).size := by
  rw [mul_comm 3,mul_assoc]
  exact (locationFrame_bound A q r s h).trans (Nat.mul_le_mul_left _ (bitsPerWord_log _ _ hB))

theorem argument_lengths (u : Env a b m t) (y z : Direct.Arg a) :
    (u.asSub.arg y).length+(u.asSub.arg z).length = y.length+z.length := by
  simp only [Sub.arg,List.length_map]

end Grid.Physical.Static.Run
