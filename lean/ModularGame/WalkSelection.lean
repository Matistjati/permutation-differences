import ModularGame.WalkReduce
import ModularGame.OfferPacking

/-!
# Keeping one proposal per distinct surviving endpoint

Each surviving endpoint has a unique selected owner among the walks.
An occurrence or vertex used in a proposal must already be a resource
of its owner's packet. Thus selection preserves all load caps.
-/
open Finset
open scoped Classical
noncomputable section
namespace ModularGame.Samples
open Virtual Matching Flow.Split

variable {I G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {M : Matching I G} {x : I → G} {X : Finset I} {σ : Equiv.Perm G}
  {h t w : G} {j Q d : ℕ}

def embed (X : Finset I) : ↥X ⊕ G → I ⊕ G := Sum.map Subtype.val id

omit [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I] in
theorem embed_injective (X : Finset I) : Function.Injective (embed (G:=G) X) := by
  intro u v eq
  cases u <;> cases v <;> simp [embed] at eq ⊢
  · exact eq
  · exact eq

abbrev Experiment (M : Matching I G) (x : I → G) (X : Finset I) (Q j : ℕ) :=
  Draws (↥X) (M.vacant x) Q j

def winner (M : Matching I G) (x : I → G) (X : Finset I) (Q j : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X Q j) (w : G)
    (i : Index (M.vacant x) Q) (o : Offer I G) :=
  walks (M.vacant x) Q j σ (values x X) h i (z i) = w ∧
  o.Valid M x h X w ∧ o.steps.length ≤ j ∧
  (∀ v ∈ o.resources M, ∃ u, embed X u = v ∧
    uses (M.vacant x) Q j σ (values x X) h u i (z i)) ∧
  i ∈ survivors σ (values x X) h z ∧ o.start = h - i.1.val ∧
  o.last = position σ (values x X) (h - i.1.val) (z i) (Fin.last j) ∧
  o.final = (z i (Fin.last j)).val

variable {z : Experiment M x X Q j}

theorem promote (ext : Extends M x σ) (mem : w ∈ surviving σ (values x X) h z) :
    ∃ i o, winner M x X Q j σ h z w i o := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  have start : h-i.1.val ∈ M.starts x h := by
    rw [starts_eq]
    exact mem_image_of_mem _ i.1.property
  obtain ⟨o,good,short,labels,sites,ends⟩ := proposal ext start (mem_filter.mp hi).2
  refine ⟨i,o,rfl,good,short,?_,hi,ends⟩
  intro v hv
  rcases mem_disjSum.mp hv with ⟨a,ha,rfl⟩ | ⟨s,hs,rfl⟩
  · obtain ⟨t,rfl⟩ := labels a ha
    exact ⟨.inl (z i t),rfl,t,rfl⟩
  obtain ⟨t,rfl⟩ := sites s hs
  exact ⟨.inr _,rfl,t,rfl⟩

structure Selection (M : Matching I G) (x : I → G) (X : Finset I) (Q j : ℕ)
    (σ : Equiv.Perm G) (h : G) (z : Experiment M x X Q j) (p : G → Offer I G)
    (owner : G → Index (M.vacant x) Q) : Prop where
  chosen : ∀ w ∈ surviving σ (values x X) h z, winner M x X Q j σ h z w (owner w) (p w)

theorem select (ext : Extends M x σ)
    (ep : 0 < (surviving σ (values x X) h z).card) :
    ∃ p owner, Selection M x X Q j σ h z p owner := by
  obtain ⟨v,hv⟩ := card_pos.mp ep
  obtain ⟨i,o,_⟩ := promote ext hv
  have line (w : G) : ∃ a b, w ∈ surviving σ (values x X) h z →
      winner M x X Q j σ h z w a b := by
    by_cases hw : w ∈ surviving σ (values x X) h z
    · obtain ⟨a,b,r⟩ := promote ext hw
      exact ⟨a,b,fun _ => r⟩
    exact ⟨i,o,fun h => (hw h).elim⟩
  choose owner p proof using line
  exact ⟨p,owner,⟨proof⟩⟩

variable {p : G → Offer I G} {owner : G → Index (M.vacant x) Q}

theorem Selection.inj (a : Selection M x X Q j σ h z p owner) :
    Set.InjOn owner ↑(surviving σ (values x X) h z) := by
  intro u hu w hw eq
  have f := (a.chosen u hu).1
  rw [eq] at f
  exact f.symm.trans (a.chosen w hw).1

theorem Selection.cap (a : Selection M x X Q j σ h z p owner)
    (low : Low (uses (M.vacant x) Q j σ (values x X) h) d z) (v : I ⊕ G) :
    (incidence M p (surviving σ (values x X) h z) v).card ≤ d := by
  let E := surviving σ (values x X) h z
  let A := incidence M p E v
  let P := uses (M.vacant x) Q j σ (values x X) h
  by_cases pos : A.Nonempty
  · obtain ⟨w,hw⟩ := pos
    obtain ⟨mem,hit⟩ := mem_filter.mp hw
    obtain ⟨u,eq,_⟩ := (a.chosen w mem).2.2.2.1 _ hit
    let B := univ.filter (fun i => P u i (z i))
    have cap : B.card ≤ d := by
      have eq : (B.card:ℝ) = load P z u := by
        rw [← show (∑ _i ∈ B, (1:ℝ)) = B.card by simp]
        unfold B load
        rw [sum_filter]
        exact sum_congr rfl fun i _ => by by_cases hi : P u i (z i) <;> simp [flag,hi]
      exact Nat.cast_le.mp (eq.le.trans (low u))
    apply le_trans _ cap
    apply card_le_card_of_injOn owner _ (a.inj.mono (filter_subset _ _))
    intro b hb
    obtain ⟨inside,uses⟩ := mem_filter.mp hb
    obtain ⟨r,same,visit⟩ := (a.chosen b inside).2.2.2.1 _ uses
    have e := embed_injective X (same.trans eq.symm)
    exact mem_filter.mpr ⟨mem_univ _,e ▸ visit⟩
  exact le_trans (Nat.le_of_eq (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos))) (Nat.zero_le _)

theorem Selection.pool (a : Selection M x X Q j σ h z p owner) (dis : Disjoint M.used X)
    (low : Low (uses (M.vacant x) Q j σ (values x X) h) d z) :
    Pool M x h X p (surviving σ (values x X) h z) (j+1) d :=
  ⟨dis,fun w hw => (a.chosen w hw).2.1,
    fun w hw => Nat.succ_le_succ (a.chosen w hw).2.2.1,a.cap low⟩

end ModularGame.Samples
