import Grid.SignedMachine

/-! Semantics of the records. The output stream is interpreted as the union
of the terms it emits. The output alphabet is fixed independently of the size. -/
namespace Grid.Complexity.Stream
open Finset Guard Row Succinct Expr
theorem singleton_coalesce {α : Type} [DecidableEq α] (a : α) (s : Finset α) : ({a} : Finset α) ∪ s = insert a s := by ext; simp

variable {m k : ℕ}

def common (m k : ℕ) :=
  write .start (load m k 0 0 0 0) ∪
    (range (m+k+2)).biUnion fun j => write .guard (load m k j 0 0 0)

def nextCell (j : Fin (m+2)) : Fin (m+3) := ⟨j.val+1,by omega⟩

theorem written_guards (m k : ℕ) :
    ((range (m+k+2)).biUnion fun j => write .guard (load m k j 0 0 0)) =
    (((univ.erase (s (m+k))).image (fun i => edge i (s (m+k)))).image place) := by
  ext u
  simp only [mem_biUnion,mem_range,mem_image,mem_erase,mem_univ,and_true,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨j,hj,h⟩
    refine ⟨nextCell ⟨j,hj⟩,by simp [nextCell,s,Fin.ext_iff],?_⟩
    simpa [write,code,run,load,inside,Block.emit,eval,place,edge,nextCell,s,eq_comm] using h
  · rintro ⟨⟨j,hj⟩,hn,rfl⟩
    have hn' : j ≠ 0 := by simpa [s,Fin.ext_iff] using hn
    refine ⟨j-1,by omega,?_⟩
    simp [write,code,run,load,inside,Block.emit,eval,place,edge,s,
      show j-1+1 = j from by omega]

theorem common_eq (m k : ℕ) (Q : Finset (Step (m+k))) :
    common m k ∪ Q.image place = (Guard.guarded Q).image place := by
  simp only [common,written_guards,Guard.guarded,image_insert,image_union]
  simp [write,code,run,load,stop,Block.emit,eval,place,edge,s,r,t,union_assoc,singleton_coalesce]

theorem raw_eq (m k : ℕ) (Q : Finset (Step (m+k))) :
    models (cells (m+k+3)) (common m k ∪ Q.image place) =
      models (cells (m+k+3)) (output Q) := by
  rw [common_eq,output,(clean_prune (place_on Q)).2.1]

def graph (G : Graph m) (a b : Fin m) :=
  common m 0 ∪ (write .ends (load m 0 0 a.val b.val 0) ∪
    G.biUnion (fun e => write .graph (load m 0 0 e.1.val e.2.val 0)))

theorem graph_eq (G : Graph m) (a b : Fin m) : graph G a b = (Guard.guarded (wires G a b)).image place := by
  rw [graph,← common_eq m 0 (wires G a b)]
  congr 1
  simp [wires,write,code,run,Block.emit,load,eval,inside,stop,place,edge,interior,s,t,
    image_image,singleton_coalesce,biUnion_singleton,Function.comp_def]


def gateOut (p : Bool) (i : Fin m) : Gate m → Finset Cube
  | .const false => write (.gate (!p) 0) (load m 0 i.val 0 0 0)
  | .const true => write (.gate (!p) 1) (load m 0 i.val 0 0 0)
  | .both a b => write (.gate (!p) 2) (load m 0 i.val a.val b.val 0)
  | .either a b => write (.gate (!p) 3) (load m 0 i.val a.val b.val 0)

def circuit (p : Bool) (C : Circuit m) :=
  common m 0 ∪ (write (.finish (!p)) (load m 0 0 C.out.val 0 0) ∪
    univ.biUnion (fun i => gateOut p i (C.gate i)))

theorem gate_eq (p : Bool) (i : Fin m) (g : Gate m) :
    gateOut p i g = (g.rules p i).image place := by
  cases p <;> cases g with
  | const v => cases v <;> simp [gateOut,Gate.rules,write,code,run,load,inside,stop,
      eval,Block.emit,place,edge,interior,s,t]
  | both _ _ | either _ _ =>
    simp [gateOut,Gate.rules,write,code,run,load,inside,stop,eval,
      Block.emit,place,edge,Guard.join,fork,interior,s,t]

theorem place_biUnion {α : Type} (V : Finset α) (f : α → Finset (Step m)) :
    (V.biUnion f).image place = V.biUnion (fun i => (f i).image place) := by
  ext u
  simp only [mem_biUnion,mem_image]
  exact ⟨fun ⟨a,⟨i,hi,ha⟩,e⟩ => ⟨i,hi,a,ha,e⟩,
    fun ⟨i,hi,a,ha,e⟩ => ⟨a,⟨i,hi,ha⟩,e⟩⟩

theorem circuit_eq (p : Bool) (C : Circuit m) :
    circuit p C = (Guard.guarded (gates p C)).image place := by
  rw [circuit,← common_eq m 0 (gates p C)]
  simp only [gate_eq,gates,image_insert,place_biUnion]
  cases p <;> simp [write,code,run,load,inside,stop,eval,Block.emit,place,edge,interior,s,t,
    singleton_coalesce]

def clauseOut (j : Fin k) (c : ThreeSAT.Clause m) :=
  write (.clause c.1.2 c.2.1.2 c.2.2.2)
    (load m k j.val c.1.1.val c.2.1.1.val c.2.2.1.val)

def clauses (F : ThreeSAT.Formula m k) :=
  common m k ∪ univ.biUnion (fun j => clauseOut j (F j))

theorem clause_eq (j : Fin k) (c : ThreeSAT.Clause m) :
    clauseOut j c = (clausesAt j c).image place := by
  obtain ⟨⟨a,p⟩,⟨b,q⟩,⟨d,r'⟩⟩ := c
  cases p <;> cases q <;> cases r' <;>
    simp [clauseOut,clausesAt,write,code,run,load,inside,stop,aux,eval,
      Block.emit,place,Guard.join,fork,interior,s,t,add_assoc]

theorem clauses_eq (F : ThreeSAT.Formula m k) :
    clauses F = (Guard.guarded (clausesQ F)).image place := by
  rw [clauses,← common_eq m k (clausesQ F)]
  simp only [clause_eq,clausesQ,place_biUnion]

end Grid.Complexity.Stream
