import ModularGame.Long.Endgame

/-!
# Pruning and playing a complete continuation family
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples Smooth

variable {I G J V : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] [DecidableEq J] [Fintype J] [DecidableEq V] [Fintype V]
  {M : Matching I G} {x : I → G} {σ : Equiv.Perm G} {h : G}
  {X Y : Finset I} {Z H : Finset G} {ℓ : ℕ} {t : Params}
  {f : ↥Z → I} {P : Series I G J V ℓ} {pay : Finset I → Prop}

namespace Series

def cull (P : Series I G J V ℓ) (T : Finset G) : Series I G ↥(keep P.seen T) V ℓ :=
  ⟨P.start ∘ Subtype.val,P.seen ∘ Subtype.val,P.base ∘ Subtype.val,
    P.tags ∘ Subtype.val,P.need ∘ Subtype.val⟩

structure Inputs (P : Series I G J V ℓ) (M : Matching I G) (x : I → G)
    (σ : Equiv.Perm G) (h : G) (X Y : Finset I) (f : ↥Z → I) (pay : Finset I → Prop) :
    Prop where
  ok : M.Valid x
  sound : P.Sound M x σ h X
  last : Last x X Y f
  dis : Disjoint M.used (X ∪ Y)
  pays : ∀ i c v, pay (insert (f v) (P.need i c))

structure Enough (P : Series I G J V ℓ) (t : Params) (H Z : Finset G) : Prop where
  many : t.N ≤ 4*Fintype.card J
  bound : Fintype.card J ≤ t.N
  prune : 64*(H.card*volume P.seen) ≤ t.N^2
  room : 4*(volume P.seen*t.K) ≤ Z.card*(t.p*(t.N*H.card))
  short : ∀ i, (P.seen i).card + 1 ≤ t.b
  cap : ∀ v, (crowd P.tags v).card ≤ t.d
  small : ∀ i, (P.tags i).card + 1 ≤ t.c
  terminal : 8*quad (fun w => (Append.load P.base w:ℝ)) ≤ (t.B:ℝ)*t.N

omit [Nonempty I] [DecidableEq V] [Fintype V] in
theorem Inputs.cull (a : P.Inputs M x σ h X Y f pay) :
    (P.cull (forbidden M x σ h)).Realizable M x σ h X Y f pay := by
  refine ⟨a.ok,?_,a.last,a.dis,fun j => kept_clear (j:=j.val) j.property,fun i => a.pays i.val⟩
  exact ⟨fun i => a.sound.initial i.val,fun i => a.sound.lines i.val,
    fun i => a.sound.supply i.val,fun i j => a.sound.starts i.val j.val,
    fun i j => a.sound.copies i.val j.val⟩

omit [Nonempty I] [DecidableEq I] [Fintype V] [AddCommGroup G] in
theorem Enough.cull (a : P.Enough t H Z) (T : Finset G) (count : T.card ≤ H.card) :
    (P.cull T).Ready t H Z := by
  have prune : 64*(T.card*volume P.seen) ≤ t.N^2 :=
    (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right _ count)).trans a.prune
  have many : t.N ≤ 8*Fintype.card ↥(keep P.seen T) := by
    rw [Fintype.card_coe]
    exact keep_bound a.many prune
  have inj := Subtype.val_injective (p:=fun i => i ∈ keep P.seen T)
  have size := Fintype.card_le_of_injective _ inj
  have vol : volume (P.cull T).seen ≤ volume P.seen :=
    volume_mono inj (fun _ => Subset.rfl)
  refine ⟨many,size.trans a.bound,?_,fun i => a.short i.val,?_,fun i => a.small i.val,?_⟩
  · exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right t.K vol)).trans a.room
  · intro v
    exact (crowd_mono inj (fun _ => Subset.rfl) v).trans (a.cap v)
  have bound : (t.N:ℝ) ≤ 8*Fintype.card ↥(keep P.seen T) := by exact_mod_cast many
  apply (pre_mono inj P.base).trans
  linarith only [a.terminal,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg t.B)]

omit [Nonempty I] [DecidableEq I] in
theorem forbidden_size (ok : M.Valid x) (σ : Equiv.Perm G) (h : G) :
    (forbidden M x σ h).card ≤ M.holes.card :=
  card_image_le.trans (ok.card_starts h).le

def applyBatch (a : P.Inputs M x σ h X Y f pay) (b : P.Enough t M.holes Z)
    (s : Setup t M.holes Z ℓ) : Spin (Progress M x ℓ t.price pay) :=
  play (b.cull _ (forbidden_size a.ok σ h)) s a.cull

theorem batch_prob (a : P.Inputs M x σ h X Y f pay) (b : P.Enough t M.holes Z)
    (s : Setup t M.holes Z ℓ) : 9/64 ≤ (applyBatch a b s).mass :=
  play_prob (b.cull _ (forbidden_size a.ok σ h)) s a.cull

end Series
end ModularGame.Long
