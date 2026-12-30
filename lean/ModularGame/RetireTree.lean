import ModularGame.TradeRetry
import ModularGame.Correction

/-!
# Adaptive retirement of excess copies

Each node designates an occurrence of a value in deficit. Every
accepting draw has a child realizing exactly its designated trade.
Rejected draws are counted by the repeat-until-accepted mean. The
path charge is the original length, before possible shortening.
-/
open Finset
noncomputable section
namespace ModularGame.Retire
open Few Mixing

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G] [DecidableEq I]
  {x : I → G} {U : Finset I} {M N : Matching I G} {H : ℕ} {j : I} {f : G → G → G}
  {p : G × G}

structure Request (x : I → G) (U : Finset I) (M : Matching I G) (j : I)
    (f : G → G → G) : Prop where
  bad : 0 < excess x U M.used
  mem : j ∈ U
  fresh : j ∉ M.used
  missing : amount x M.used (x j) < amount x U (x j)
  pair : ∀ h, M.Pairing x h (f h)

def choices (x : I → G) (U : Finset I) (M : Matching I G) (j : I)
    (f : G → G → G) := Trade.accepted M x j (eligible x U M.used) f

def Child (x : I → G) (U : Finset I) (M N : Matching I G) (j : I)
    (f : G → G → G) (p : G × G) :=
  ∃ i ∈ eligible x U M.used, Trade.source M x i j = f p.1 p.2 ∧
  ∃ c, Trade.Exchange M N x i j p.1 c ∧ N.Valid x ∧ N.used = insert j (M.used.erase i) ∧
    c ≤ Trade.charge M x p

omit [DecidableEq I] in
theorem request (size : U.card = Fintype.card G) (ok : M.Valid x) (pos : 0 < M.holes.card)
    (bad : 0 < excess x U M.used) : ∃ j f, Request x U M j f := by
  have small : M.used.card < U.card := by
    rw [size]
    rw [ok.card_holes] at pos
    omega
  obtain ⟨j,hj,fresh,missing⟩ := shortage x small
  choose f pair using fun h => Matching.pairing_exists ok h
  exact ⟨j,f,bad,hj,fresh,missing,pair⟩

omit [DecidableEq I] in
theorem Request.pos (a : Request x U M j f) (ok : M.Valid x) (mp : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) : 0 < (choices x U M j f).card := by
  have sub : eligible x U M.used ⊆ M.used := filter_subset _ _
  rw [choices,Trade.count ok a.pair sub]
  exact Nat.mul_pos mp (Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos a.bad).trans_le bound.many))

theorem Request.child (a : Request x U M j f) (ok : M.Valid x)
    (hp : p ∈ choices x U M j f) : ∃ N, Child x U M N j f p := by
  obtain ⟨mem,hit⟩ := mem_filter.mp hp
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  have hs := (mem_product.mp mem).2
  obtain ⟨_,trace⟩ := a.pair p.1 p.2 hs
  have start : Trade.source M x i j ∈ M.starts x p.1 := by
    rw [eq]
    exact Matching.mem_starts.mpr trace.stop
  have old : M.Reaches x p.1 p.2 (Trade.source M x i j) := by
    rw [eq]
    exact (a.pair p.1).reach hs
  obtain ⟨N,c,trade,valid,used,le⟩ := Trade.exchange ok (mem_filter.mp hi).1 a.fresh
    (Matching.mem_holes.mp hs) start old
  exact ⟨N,i,hi,eq,c,trade,valid,used,le⟩

theorem Child.result (d : Child x U M N j f p) (a : Request x U M j f)
    (bound : Bounded x U M.used (Fintype.card G) H) :
    Bounded x U N.used (Fintype.card G) H ∧
      ∃ c, Step x U M N c ∧ c ≤ Trade.charge M x p := by
  obtain ⟨i,hi,_,c,trade,valid,used,le⟩ := d
  obtain ⟨next,less,same⟩ := reduce hi a.fresh a.missing used bound
  exact ⟨next,c,⟨⟨i,hi,j,a.mem,_,a.fresh,a.missing,trade,used⟩,valid,same,less⟩,le⟩

inductive Plan (x : I → G) (U : Finset I) : Matching I G → ℝ → Prop
  | done {M : Matching I G} (clean : excess x U M.used = 0) : Plan x U M 0
  | next {M : Matching I G} {j : I} {f : G → G → G}
      {N : G × G → Matching I G} {c : G × G → ℝ}
      (req : Request x U M j f)
      (step : ∀ p ∈ choices x U M j f, Child x U M (N p) j f p)
      (children : ∀ p ∈ choices x U M j f, Plan x U (N p) (c p)) :
      Plan x U M (Retry.mean (events M) (choices x U M j f) 1
        (fun p => Trade.charge M x p + c p))

theorem plan_exists {M : Matching I G}
    (size : U.card = Fintype.card G) (ok : M.Valid x) (pos : 0 < M.holes.card)
    (bound : Bounded x U M.used (Fintype.card G) H) : ∃ c, Plan x U M c := by
  by_cases clean : excess x U M.used = 0
  · exact ⟨0,.done clean⟩
  obtain ⟨j,f,req⟩ := request size ok pos (Nat.pos_of_ne_zero clean)
  have next : ∀ p, ∃ N c, p ∈ choices x U M j f → Child x U M N j f p ∧ Plan x U N c := by
    intro p
    by_cases hp : p ∈ choices x U M j f
    · obtain ⟨N,r⟩ := req.child ok hp
      obtain ⟨keep,_,one,_⟩ := r.result req bound
      have same : N.holes.card = M.holes.card := by
        rw [one.valid.card_holes,one.same,ok.card_holes]
      obtain ⟨c,tree⟩ := plan_exists size one.valid (by rwa [same]) keep
      exact ⟨N,c,fun _ => ⟨r,tree⟩⟩
    exact ⟨M,0,fun h => (hp h).elim⟩
  choose N c children using next
  exact ⟨_,.next (N:=N) (c:=c) req (fun p hp => (children p hp).1)
    (fun p hp => (children p hp).2)⟩
termination_by excess x U M.used
decreasing_by have := one.less; omega

end ModularGame.Retire
