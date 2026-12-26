import Grid.BudgetRunEdgeMeter

/-! Increasing the row, incidence and budget caps preserves the charge. -/
namespace Grid.BudgetRun
open Pipeline.Binary

private theorem wordPrice_mono {n N : ℕ} (h : n ≤ N) : wordPrice n ≤ wordPrice N := by
  unfold wordPrice
  gcongr

private theorem slotBitPrice_mono {n N : ℕ} (h : n ≤ N) :
    slotBitPrice n ≤ slotBitPrice N := by
  have hw : 4*n+12 ≤ 4*N+12 := by omega
  have h₁ := Nat.mul_le_mul_left 4 (wordPrice_mono hw)
  have h₂ := Nat.mul_le_mul_left 80 hw
  exact Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 29

private theorem coreReadPrice_mono {n N : ℕ} (h : n ≤ N) :
    coreReadPrice n ≤ coreReadPrice N :=
  Nat.add_le_add_right (Nat.add_le_add (slotBitPrice_mono h) (wordPrice_mono (by omega))) 1

private theorem width_mono {n N : ℕ} (h : n ≤ N) : rowWordWidth n ≤ rowWordWidth N := by
  unfold rowWordWidth
  omega

private theorem scanPart_mono {r R p P s S n N : ℕ} (hr : r ≤ R)
    (hp : p ≤ P) (hs : s ≤ S) (hn : n ≤ N) (k c : ℕ) :
    ((r+k*p+c)*s+2)*n ≤ ((R+k*P+c)*S+2)*N :=
  Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hr (Nat.mul_le_mul_left _ hp)) _) hs) 2) hn

private theorem holeCharge_mono {n N e E : ℕ} (hn : n ≤ N) (he : e ≤ E) :
    holeRowCharge n e ≤ holeRowCharge N E := by
  have hw := width_mono hn
  have hr := coreReadPrice_mono hw
  have hp := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (wordPrice_mono hw)) 3
  have hs : 6*(n+1) ≤ 6*(N+1) := by omega
  unfold holeRowCharge
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have hb := scanPart_mono hr hp hs hn 1 2
  simp only [Nat.one_mul] at hb
  exact Nat.add_le_add (Nat.add_le_add_right (scanPart_mono hr hp hs he 3 8) 1) hb

private theorem guardedCharge_mono {n N e E : ℕ} (hn : n ≤ N) (he : e ≤ E) :
    guardedRowCharge n e ≤ guardedRowCharge N E := by
  have hw := width_mono hn
  have hr := slotBitPrice_mono hw
  have hp := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (wordPrice_mono hw)) 3
  have hs : 6*(n+1) ≤ 6*(N+1) := by omega
  have hWord := Nat.mul_le_mul_left 4 (wordPrice_mono hw)
  have ha := scanPart_mono hr hp hs he 3 8
  have hb := scanPart_mono hr hp hs hn 1 2
  simp only [Nat.one_mul] at hb
  have hc := Nat.mul_le_mul (Nat.add_le_add_right hr 1) hs
  unfold guardedRowCharge
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hWord ha) 1) hb) 1) hc

theorem tablePrice_mono {n N e E b B : ℕ} (hn : n ≤ N)
    (he : e ≤ E) (hb : b ≤ B) :
    bitTableCharge n e b ≤ bitTableCharge N E B := by
  have hc : coverBitCharge n e ≤ coverBitCharge N E := by
    unfold coverBitCharge
    gcongr
  have hR : fullRowCap n ≤ fullRowCap N := by unfold fullRowCap; gcongr
  have hh := Nat.add_le_add_right (Nat.mul_le_mul hR (Nat.add_le_add_right
    (Nat.add_le_add (holeCharge_mono hn he) (Nat.mul_le_mul_left 10 hR)) 4)) 1
  have hg := Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (guardedCharge_mono hn he) 1) hR) 1
  have ha := Nat.add_le_add_right (Nat.mul_le_mul_left 10 (Nat.add_le_add hb hR)) 2
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hh) hg) ha) 16

end Grid.BudgetRun
