import ModularGame.Operational.Local

/-!
# Combined estimates for a single attempted scan

Each width estimate bounds the total
number of entries in one candidate record by L, for every outcome of the
preparation and the packet draws. The joint estimate charges both the
actual routing and 64L reserved slots per local comparison.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Long Matching Virtual

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {M P N : Matching I G} {x : I → G} {w L d Λ fee : ℕ}
  {D : Finset G} {X Y Z : Finset I} {h k : G}
  {σ : Equiv.Perm G} {T S : Finset G} [DecidableEq I] {p : G → Offer I G}

theorem flow_and_scan (ok : M.Valid x) (u : Sizes M x X Z d w L Λ)
    (few : D.card ≤ w) (path : Shuffled x M (Few.steps M.holes.card w) P)
    (z : Draws ↥X (P.vacant x) (Short.Count M L) (Scale.time w))
    {bp : 0 < w^6} {cp : 0 < length (Fintype.card G) M.holes.card d L*w^10}
    (run : Routing (Blocking.trial D σ (values x X) h z bp cp))
    (made : fee=0 ∨ Gain P N x h k Y p S T fee)
    {pairs : ℕ} (tested : pairs ≤ P.holes.card^2) :
    spent x M w L fee (run.spent + 64*(pairs*L)) ≤ trialCharge x M w L L ∧
      trialCharge x M w L L ≤ Fintype.card G*(Λ:ℝ) := by
  refine ⟨fee_bound x M w L ?_ ?_,trialCharge_le ok u.setting u.slack le_rfl⟩
  · rcases made with rfl|g
    · exact Nat.zero_le _
    exact reflection (path.valid ok) g
  have eq := (path.valid ok).card_vacant.trans (path.holes ok)
  have short : length (Fintype.card G) M.holes.card d L*w^10 ≤ L := by
    have le := u.marks
    rw [mul_assoc 32] at le
    omega
  have fp : 0 < (P.vacant x).card * Short.Count M L := by
    rw [eq]
    exact Nat.mul_pos u.setting.range.mp u.setting.range.qp
  rw [path.holes ok] at tested
  apply (Nat.add_le_add_right (run.cost_bound fp) _).trans
  exact (local_allowance (Blocking.trial D σ (values x X) h z bp cp)
    u.setting few short tested).trans_eq
    (congrArg (fun m => Long.allowance (Fintype.card G) (m*Short.Count M L) L w) eq)

theorem short_width (ok : M.Valid x) (s : Short.Size M X w L)
    {z : Experiment M x X (Short.Count M L) (Scale.time w)}
    {owner : G → Index (M.vacant x) (Short.Count M L)}
    (sel : Selection M x X (Short.Count M L) (Scale.time w) σ h z p owner)
    (a : G) (ha : a ∈ surviving σ (values x X) h z) :
    ((p a).resources M).card + (markedHoles M x h p a).card ≤ L := by
  have nr := resources_size M (p a)
  have mk : (markedHoles M x h p a).card ≤ (p a).steps.length+1 :=
    (marks_card ok h _).trans ((p a).sites_size M)
  have depth := (sel.chosen a ha).2.2.1
  unfold Scale.time at depth
  have := s.lo
  have := s.wide
  omega

variable {J V : Type*} {ℓ : ℕ} {R : Finset G}

omit [DecidableEq I] in
theorem long_width (ok : P.Valid x) (u : Sizes M x X Z d w L Λ)
    (A : Series I G J V ℓ)
    (small : ∀ i, (A.tags i).card + 1 ≤ Scale.time w + 4)
    (short : ∀ i, (A.seen i).card + 1 ≤ Scale.time w +
      4*(length (Fintype.card G) M.holes.card d L*w^10)+3)
    (z : Append.Draw J R) (i : J) :
    (A.allTags z i).card + (A.seen i).card + (A.marking P x σ h i).card ≤ L := by
  have tag := Series.tag_size small z i
  have mk := Series.marking_size ok A σ h i
  have depth := short i
  have m := u.marks
  rw [mul_assoc 32] at m
  unfold Scale.time at tag depth
  have := u.setting.wide
  have := u.lo
  omega


open Flow.Split
theorem routed_width (ok : P.Valid x) (u : Sizes M x X Z d w L Λ)
    {F B Q : ℕ} {U : Finset G}
    {W : Multiset (Journey D σ)} {job : Idx W → Index U Q}
    {z : Draws ↥X U Q (Scale.time w)}
    (b : Paths (available σ (values x X) h z) D U F B
      (length (Fintype.card G) M.holes.card d L*w^10) σ W)
    (a : Routed.Copies x Y D ℓ (4*(length (Fintype.card G) M.holes.card d L*w^10)))
    (y : Append.Draw (Idx W) R) (i : Idx W) :
    let A := Routed.bundle W job a h z
    (A.allTags y i).card + (A.seen i).card + (A.marking P x σ h i).card ≤ L := by
  intro A
  exact long_width ok u A (Routed.small W job a h z)
    (fun t => (Routed.short b a job t).trans (by omega)) y i

theorem lists_width {β : Type*} [DecidableEq β] (ok : P.Valid x) (u : Sizes M x X Z d w L Λ)
    {Q : ℕ} {U W : Finset G}
    (B : β → Finset I) (g : β → ℕ → I)
    (z : ListWalk.BatchDraws ↥X β U Q (Scale.time w) (ListWalk.Span M d L))
    (y : Append.Draw (ListWalk.Kept W σ (values x X) (ListWalk.project x g) h z) R)
    (i : ListWalk.Kept W σ (values x X) (ListWalk.project x g) h z) :
    let A := ListWalk.bundle W σ x B g h z ℓ
    (A.allTags y i).card + (A.seen i).card + (A.marking P x σ h i).card ≤ L := by
  intro A
  refine long_width ok u A (ListWalk.small B g ℓ) ?_ y i
  have large := Nat.le_mul_of_pos_right (ListWalk.Span M d L) (pow_pos u.wp 10)
  unfold ListWalk.Span at large
  intro t
  apply (ListWalk.short B g ℓ t).trans
  unfold ListWalk.Span
  omega

end ModularGame.Operational
