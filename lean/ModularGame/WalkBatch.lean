import ModularGame.WalkSelection

/-!
# A successful short-walk batch with explicit gain and cost

Each good reflection and packet collection leads to a supply of
distinct endpoints. At least half the endpoint-partner draws then
give a second reflection admitting a batch at every specified limit.
-/
open Finset
noncomputable section
namespace ModularGame.Samples
open Virtual Matching Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {M : Matching I G} {x : I → G} {X : Finset I} {σ : Equiv.Perm G}
  {h t : G} {j Q d r B C : ℕ} {z : Experiment M x X Q j}

def sufficient (n m Q C r limit g : ℕ) :=
  limit ≤ 2*g ∨ m*Q*m ≤ 32768*C*n*(1+8*r)*g

def Productive (M : Matching I G) (x : I → G) (X : Finset I) (Q j C d r : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X Q j) :=
  let E := surviving σ (values x X) h z
  ∃ p owner, Selection M x X Q j σ h z p owner ∧
    Pool M x h X p E (j+1) d ∧
    0 < E.card ∧ M.holes.card*Q ≤ 32*C*E.card ∧
    E.card*M.holes.card ≤
      2*((E ×ˢ M.holes).filter (fun q => q.1 + q.2 ∈ Virtual.axes M x h p E r)).card ∧
    ∀ k ∈ Virtual.axes M x h p E r, ∀ limit, ∃ S T N fee,
      Batch M N x h k X p E S T r (j+1) limit fee ∧
      sufficient (Fintype.card G) M.holes.card Q C r limit T.card

omit [DecidableEq I] in
theorem surviving_size (ok : M.Valid x) (h : G) (z : Experiment M x X Q j)
    (σ : Equiv.Perm G) :
    (surviving σ (values x X) h z).card ≤ M.holes.card*Q := by
  apply card_image_le.trans
  have n := card_le_univ (survivors σ (values x X) h z)
  simpa only [Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ok.card_vacant] using n

variable [Fintype I] [Nonempty I]

theorem Ready.productive (ok : M.Valid x) (ext : Extends M x σ) (dis : Disjoint M.used X)
    (room : 4*(j+1) ≤ M.holes.card) (qp : 0 < Q) (rp : 0 < r)
    (holes : ∀ χ ≠ 0, ‖Endpoints.spectrum M.holes χ‖^2 ≤ B)
    (budget : Budget (Fintype.card G) M.holes.card (M.holes.card*Q) B d (j+1) r)
    (ready : Ready σ (values x X) h z C d) :
    Productive M x X Q j C d r σ h z := by
  let E := surviving σ (values x X) h z
  have size : M.holes.card*Q ≤ 32*C*E.card := by
    rw [← ok.card_vacant]
    exact_mod_cast ready.2
  have hp : 0 < M.holes.card := by omega
  have ep : 0 < E.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos hp qp) size)
  obtain ⟨p,owner,a⟩ := select ext ep
  have pool : Pool M x h X p E (j+1) d := a.pool dis ready.1
  have many := pool.good ok ep rp holes room hp (surviving_size ok h z σ) budget
  refine ⟨p,owner,a,pool,ep,size,many,?_⟩
  intro k hk limit
  obtain ⟨S,T,N,fee,batch⟩ := pool.batch ok ep hp hk limit
  refine ⟨S,T,N,fee,batch,?_⟩
  rcases batch.amount with left | right
  · exact Or.inl left
  right
  have step := Nat.mul_le_mul_right M.holes.card size
  have gain := Nat.mul_le_mul_left (32*C) right
  linarith only [step,gain]

variable [Nonempty ↥X] {D : Finset (AddChar G ℂ)}

theorem short_batch (ok : M.Valid x) (ext : Extends M x σ) (dis : Disjoint M.used X)
    (room : 4*(j+1) ≤ M.holes.card) (qp : 0 < Q) (rp : 0 < r) (cp : 0 < C)
    (holes : ∀ χ ≠ 0, ‖Endpoints.spectrum M.holes χ‖^2 ≤ B)
    (vacancies : ∀ χ ≠ 0, ‖Endpoints.spectrum (M.vacant x) χ‖^2 ≤ B)
    (budget : Budget (Fintype.card G) M.holes.card (M.holes.card*Q) B d (j+1) r)
    (few : Smooth.Exceptions (law (values x X)) D) (time : Fintype.card G ≤ 2^j)
    (energy : (Q:ℝ)^2 * ((M.holes.card^2 + B*(1+2*D.card))/(Fintype.card G:ℝ)) +
        M.holes.card*Q ≤ C*(M.holes.card*(Q:ℝ)))
    (losses : errorRate j M.holes.card (Fintype.card G) X.card ≤ 1/16)
    (loads : (X.card + (Fintype.card G:ℝ)) *
      Real.exp (2*intensity M.holes.card X.card Q j-d) ≤ 1/8) :
    avg (fun h => avg (fun z => flag (¬ Productive M x X Q j C d r σ h z))) ≤ 3/8 := by
  have hp : 0 < M.holes.card := by omega
  have pre := walk_success (Q:=Q) (d:=d) (C:=C) (B:=B) few time vacancies
    (Nat.cast_nonneg _) (by rw [ok.card_vacant]; positivity) (by positivity)
    (by rwa [ok.card_vacant]) (by rwa [ok.card_vacant,Fintype.card_coe])
    (by rwa [ok.card_vacant,Fintype.card_coe]) σ
  apply le_trans _ pre
  apply mono
  intro h
  apply mono
  intro z
  by_cases a : Ready σ (values x X) h z C d
  · have yes := a.productive ok ext dis room qp rp holes budget
    simp [flag,a,yes]
  rw [flag_of a]
  unfold flag
  split <;> norm_num

end ModularGame.Samples
