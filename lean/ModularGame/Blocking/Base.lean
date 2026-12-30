import ModularGame.Long.Network

/-!
# The residual graph for the split network

We store the current flow as a circulation. Its back arc records
the value and is excluded from all residual searches. Saturation
of a transition is tested at the fixed global bound F, while any
reachable flow in fact uses at most its current value on a link.
-/
open Finset
noncomputable section
namespace ModularGame.Blocking
open Flow Flow.Split

structure Data (G : Type*) [Fintype G] where
  s : G → ℕ
  D : Finset G
  σ : Equiv.Perm G
  F : ℕ
  B : ℕ
  C : ℕ
  bp : 0 < B
  cp : 0 < C
  bound : ∑ q, s q ≤ F

abbrev Dart (G : Type*) := Bool × Arc G
def fwd {G : Type*} (e : Arc G) : Dart G := (true,e)
def bwd {G : Type*} (e : Arc G) : Dart G := (false,e)

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  {N : Data G} {f : Arc G → ℕ} {k : ℕ} {q g : G}

namespace Data
def net (N : Data G) (k : ℕ) := Long.graph N.s N.D k N.B N.C N.σ

abbrev Valid (N : Data G) (k : ℕ) (f : Arc G → ℕ) := (N.net k).Circulation f

def cap (N : Data G) := Long.caps N.s N.D N.F N.B N.C

def fromV (N : Data G) (d : Dart G) := if d.1 then tail d.2 else head N.σ d.2

def toV (N : Data G) (d : Dart G) := if d.1 then head N.σ d.2 else tail d.2

def residual (N : Data G) (f : Arc G → ℕ) (d : Dart G) :=
  d.2 ≠ back ∧ if d.1 then f d.2 < N.cap d.2 else 0 < f d.2

def stored (N : Data G) (d : Dart G) := d.2 ≠ back ∧ 0 < N.cap d.2

def horizon (N : Data G) := 20*N.C

def used (_N : Data G) (f : Arc G → ℕ) : Finset G :=
  univ.filter (fun v => 0 < f (gate v))

def supply (N : Data G) := univ.filter (fun v => 0 < N.s v)

omit [AddCommGroup G] [DecidableEq G] in
theorem reserve (N : Data G) : N.supply.card ≤ N.F := by
  apply le_trans _ N.bound
  apply le_trans _ (sum_le_sum_of_subset (subset_univ N.supply))
  rw [← Nat.mul_one N.supply.card,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hv => (mem_filter.mp hv).2

theorem empty (N : Data G) : N.Valid 0 (fun _ => 0) := by
  refine ⟨fun _ => Nat.zero_le _,?_,fun _ => by simp⟩
  rintro (a|a) h
  · rfl
  cases h

theorem cap_mono (N : Data G) (kl : k ≤ N.F) (e : Arc G) :
    (N.net k).cap e ≤ N.cap e := by
  rcases e with _|_|_|_|⟨q,g⟩
  · exact kl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  simp only [net,cap,Long.graph,Long.caps]
  split <;> omega
end Data

structure Sound (N : Data G) (k : ℕ) (f : Arc G → ℕ) : Prop where
  valid : N.Valid k f
  host : ∀ q, 0 < f (gate q) → 0 < f (drain q)

theorem zero (N : Data G) : Sound N 0 (fun _ => 0) := ⟨N.empty,fun _ => id⟩

namespace Sound
variable (h : Sound N k f)
include h

theorem value : k ≤ N.F := by
  rw [← Long.total h.valid]
  exact (sum_le_sum (s:=univ) (fun q _ => show f (feed q) ≤ N.s q from
    h.valid.bounded (feed q))).trans N.bound

theorem covered (e : Arc G) : f e ≤ N.cap e :=
  (h.valid.bounded e).trans (N.cap_mono h.value _)

theorem store {d : Dart G} (ok : N.residual f d) : N.stored d := by
  refine ⟨ok.1,?_⟩
  have cmp := h.covered d.2
  have := ok.2
  split at this <;> omega

theorem drained : (∑ q, f (drain q)) = k := by
  have e := h.valid.conserved sink
  have size : f back = k := h.valid.forced back rfl
  rw [← size]
  simpa [Data.net,Long.graph,head,tail,Fintype.sum_sum_type,source,sink,minus,plus,
    drain,back] using e

theorem count : (N.used f).card ≤ k := by
  rw [← h.drained]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (N.used f)))
  rw [← Nat.mul_one (N.used f).card,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun q hq => h.host q (mem_filter.mp hq).2

theorem gate_total : (∑ q, f (gate q)) ≤ k*N.C := by
  have eq : (∑ q, f (gate q)) = ∑ q ∈ N.used f, f (gate q) := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro q _ off
    exact Nat.eq_zero_of_not_pos fun p => off (mem_filter.mpr ⟨mem_univ _,p⟩)
  rw [eq]
  apply le_trans _ (Nat.mul_le_mul_right _ h.count)
  exact sum_le_card_nsmul _ _ _ (fun q _ => h.valid.bounded (gate q))

theorem drain_le (q : G) : f (drain q) ≤ f (gate q) := by
  have e := (Long.balance h.valid).leave q
  exact (Nat.le_add_right _ _).trans_eq e

theorem link_le (q g : G) : f (link q g) ≤ f (gate q) := by
  have e := (Long.balance h.valid).leave q
  apply le_trans _ ((Nat.le_add_left _ _).trans_eq e)
  unfold sumAt
  have s := single_le_sum (f:=fun a : G × G =>
    if a.1=q then f (link a.1 a.2) else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ (q,g))
  simpa only [ite_true] using s

end Sound
end ModularGame.Blocking
