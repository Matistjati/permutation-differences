import ModularGame.OfferResources

/-!
# From endpoint and resource counts to a batch of insertions

Half the draws of an endpoint and partner give a good second
reflection. Every such reflection admits a packing and a realization
with the prescribed limit on the number of selected walks.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching Endpoints

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]
  [Fintype G] [Fintype I] {M N : Matching I G} {x : I → G} {h k : G}
  {b d r B n m e U : ℕ} {S T E : Finset G} {X : Finset I} {p : G → Offer I G}

def Budget (n m U B d b r : ℕ) :=
  (d*m^2 + B*n)*(2*b) + 4*U*m*b + 8*B*n ≤ n*(r*m)

theorem Budget.small (budget : Budget n m U B d b r) (sub : e ≤ U) :
    Marks.cost n m e B d (2*b) 0 b ≤ n*(r*(e*m)) := by
  unfold Budget at budget
  unfold Marks.cost allowance
  linarith only [Nat.mul_le_mul_right e budget,Nat.mul_le_mul_right (4*m*b*e) sub]

def axes (M : Matching I G) (x : I → G) (h : G) (p : G → Offer I G)
    (E : Finset G) (r : ℕ) :=
  Marks.good E M.holes (markedHoles M x h p) (conflicts M p E) r

structure Pool (M : Matching I G) (x : I → G) (h : G) (X : Finset I)
    (p : G → Offer I G) (E : Finset G) (b d : ℕ) : Prop where
  dis : Disjoint M.used X
  ready : ∀ w ∈ E, (p w).Valid M x h X w
  short : ∀ w ∈ E, (p w).steps.length+1 ≤ b
  freq : ∀ v, (incidence M p E v).card ≤ d

omit [Fintype I] in
theorem Pool.marks (a : Pool M x h X p E b d) (ok : M.Valid x) (w : G) (hw : w ∈ E) :
    (markedHoles M x h p w).card ≤ b :=
  (marks_card ok h _).trans (((p w).sites_size M).trans (a.short w hw))

theorem Pool.good (a : Pool M x h X p E b d) (ok : M.Valid x)
    (ep : 0 < E.card) (rp : 0 < r)
    (flat : ∀ χ ≠ 0, ‖Endpoints.spectrum M.holes χ‖^2 ≤ B)
    (low : 4*b ≤ M.holes.card) (hp : 0 < M.holes.card) (sub : E.card ≤ U)
    (budget : Budget (Fintype.card G) M.holes.card U B d b r) :
    E.card * M.holes.card ≤
      2*((E ×ˢ M.holes).filter (fun q => q.1 + q.2 ∈ axes M x h p E r)).card := by
  exact (Marks.pack ep hp rp flat (a.marks ok) low (mirror M p E) (covered M p E)
    (fun v _ => a.freq v) (total_incidence M a.short)
    (by simp [edges]) (budget.small sub)).1

structure Batch (M N : Matching I G) (x : I → G) (h k : G) (X : Finset I)
    (p : G → Offer I G) (E S T : Finset G) (r b limit z : ℕ) : Prop where
  run : Gain M N x h k X p S T z
  sub : S ⊆ E
  cap : S.card ≤ limit
  labels : (consumed p S T).card ≤ S.card*b
  amount : limit ≤ 2*T.card ∨ E.card*M.holes.card ≤
    1024 * Fintype.card G * (1+8*r) * T.card

omit [Fintype I] in
theorem Pool.batch [Nonempty I] (a : Pool M x h X p E b d) (ok : M.Valid x)
    (ep : 0 < E.card) (hp : 0 < M.holes.card)
    (axis : k ∈ axes M x h p E r) (limit : ℕ) :
    ∃ S T N z, Batch M N x h k X p E S T r b limit z := by
  obtain ⟨A,out⟩ := Marks.on_axis ep hp (mirror M p E) axis
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (min_le_right limit A.card)
  have chosen := (chosen_of_result a.dis a.ready out).restrict sub
  obtain ⟨T,N,z,g⟩ := chosen.realize ok
  have inside := sub.trans out.sub
  refine ⟨S,T,N,z,g,inside,size.le.trans (min_le_left _ _),
    g.consumption_bound (fun w hw => a.short w (inside hw)),?_⟩
  rcases le_total limit A.card with left | right
  · rw [min_eq_left left] at size
    exact Or.inl (size.symm.le.trans g.size)
  rw [min_eq_right right] at size
  have half := size.symm.le.trans g.size
  right
  exact out.size.trans ((Nat.mul_le_mul_left _ half).trans_eq (by ring))

end ModularGame.Virtual
