import ModularGame.Reserve.Program

/-!
# Certifying one layer of the algorithm

The cost from the recursive calls is a common bound per element.
Its coefficient in the full bound is the parent order, since the
sum of all child orders is that same order.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Reserve

universe u v
variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {T w Λ L M F : ℕ} {S : Finset G}
  {a b : I ≃ G} {r : Report} {child : Child.{u}}

theorem fourth_branch (child : Child.{u})
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (lo : Fintype.card G ≤ T^5) (small : T < Λ^100)
    (big : Fintype.card G < 2^w) (wp : 1024 ≤ w) (base : w^200 ≤ Λ) :
    Achieved child x T w Λ (nodeCap (Fintype.card G) T Λ) := by
  obtain ⟨a,b,c,cost,done,run,_,lim,last,fee⟩ :=
    expected_abelian size zero (fourth_pow lo small) big (by omega)
  exact ⟨_,a,b,.fourth small run,⟨lim,last⟩,rfl,fee.trans (fourth_cap wp base)⟩

theorem heavy_branch (child : Child.{u})
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (base : Base (Fintype.card G) T w Λ L M) (many : Heavy x L) :
    Achieved child x T w Λ (nodeCap (Fintype.card G) T Λ) := by
  obtain ⟨Y,few,weight⟩ := many
  obtain ⟨H,d,c,cost,done,counts,same,inside,proc,left,right,fee,a,b,z,route,_⟩ :=
    Hierarchy.frequent_abelian size zero few weight base.big
  exact ⟨_,a,b,.heavy base counts same inside proc route,⟨left,right⟩,rfl,
    fee.trans base.heavy_bound⟩

theorem short_branch (child : Child.{u}) (size : Fintype.card I = Fintype.card G)
    (zero : ∑ i, x i = 0) (short : Brief x T w Λ L M) :
    Achieved child x T w Λ (nodeCap (Fintype.card G) T Λ) := by
  obtain ⟨F,h,many,stop⟩ := short
  obtain ⟨r,run⟩ := direct_exists h size zero many stop
  obtain ⟨a,b,result⟩ := run.output
  obtain ⟨lim,one,fee,_⟩ := run.check size
  refine ⟨_,a,b,.short h stop result,lim.add _,one,?_⟩
  rw [Report.add]
  dsimp only
  rw [add_comm]
  exact (add_le_add fee le_rfl).trans h.direct_bound

theorem walk_branch (child : Child.{u}) (h : Setup x S T w Λ L M F)
    (room : L/64 ≤ S.card) {k : Kit I}
    (packed : Packed x univ S (Fintype.card G) M F L w Λ k) :
    Achieved child x T w Λ (nodeCap (Fintype.card G) T Λ) := by
  obtain ⟨r,run⟩ := packed.use (h:=h) room
  obtain ⟨a,b,result⟩ := run.output
  obtain ⟨⟨lim,fee,_,hi,_⟩,lo⟩ := run.check
  have work : (r.add (initCap (Fintype.card G) L Λ)).pay ≤
      initCap (Fintype.card G) L Λ + attemptCap (Fintype.card G) L w Λ :=
    add_le_add le_rfl fee
  have nn : 0 ≤ initCap (Fintype.card G) L Λ + attemptCap (Fintype.card G) L w Λ := by
    unfold initCap attemptCap flightCap finalCap
    positivity
  exact ⟨_,a,b,.walk h result,(lim.add _).retry lo hi,rfl,
    (Report.retry_cost (b:=r.add (initCap (Fintype.card G) L Λ)) lo work nn).trans h.size.attempt_bound⟩

def Supported (child : Child.{u}) (n : ℕ) (rate : ℝ) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    2*Fintype.card H ≤ n → ∀ z : H → H, ∑ i, z i = 0 →
      ∃ (r : Report) (p t : Equiv.Perm H),
        child H z r p t ∧ (∀ i, z i = p i + t i) ∧ Solves z r (Fintype.card H*rate)

variable {rate : ℝ}

theorem family_branch (kids : Supported child (Fintype.card G) rate)
    (h : Setup x S T w Λ L M F) (room : L/64 ≤ S.card)
    (focus : Concentrated x univ S L F w Λ) :
    Achieved child x T w Λ (Fintype.card G*rate+nodeCap (Fintype.card G) T Λ) := by
  classical
  obtain ⟨K,fK,⟨d⟩⟩ := split_family h room focus
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  have half : 2*Fintype.card K ≤ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact half_order d.proper
  obtain ⟨f,post⟩ := d.post
  choose data p t traces sums reports using fun i => kids K half (d.z i) (d.balanced i)
  have answered : d.Answers p t := sums
  obtain ⟨a,b,result⟩ := (post (p,t) answered).output
  obtain ⟨lim,one,fee,_⟩ := d.total_check reports
  refine ⟨_,a,b,.subgroup h d post traces answered result,lim.add _,one,?_⟩
  change initCap _ _ _ + (d.total data).pay ≤ _
  linarith only [fee,h.size.return_bound]

theorem moderate (kids : Supported child (Fintype.card G) rate) (nn : 0 ≤ rate)
    (size : Fintype.card I = Fintype.card G) (zero : ∑ i, x i = 0)
    (base : Base (Fintype.card G) T w Λ L M)
    (many : Fintype.card G ≤ 2*(light univ x M).card) :
    Achieved child x T w Λ (Fintype.card G*rate+nodeCap (Fintype.card G) T Λ) := by
  have inc : nodeCap (Fintype.card G) T Λ ≤ Fintype.card G*rate+nodeCap (Fintype.card G) T Λ :=
    le_add_of_nonneg_left (by positivity)
  rcases base.middle size zero many with short|⟨F,S,h,room,_⟩
  · exact (short_branch child size zero short).enlarge inc
  rcases h.size.kits rfl h.many (S:=S) (fun g hg => (h.targets g hg).1) with
    ⟨k,packed⟩|focus
  · exact (walk_branch child h room packed).enlarge inc
  exact family_branch kids h room focus

end ModularGame.Reserve
