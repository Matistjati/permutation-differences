import ModularGame.Long.Progress

/-!
# Law of the greedy scan followed by the two reflections

The endpoint and the source hole are chosen jointly, then the
permutation on the remaining endpoint set is chosen uniformly.
A successful outcome records the actual scan and the selected
subset of accepted endpoints.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Samples

namespace Spin
variable {A G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {valid : A → Prop} {E H : Finset G} {L : G → Finset G}
  {C : Finset (G×G)} {R : ℕ} {out : G → Finset G → A → Prop}

abbrev Order (E H : Finset G) (L : G → Finset G) (k : G) :=
  Equiv.Perm ↥(Marks.remain E H L k)

def Run (E H : Finset G) (L : G → Finset G) (C : Finset (G×G))
    (out : G → Finset G → A → Prop) (k : G) (π : Order E H L k) (a : A) :=
  let D := Marks.graph E H L C k
  let V := Marks.remain E H L k
  ∃ S, After V D (firstSet V D π) S ∧ out k S a

def Ordered (E H : Finset G) (L : G → Finset G) (C : Finset (G×G))
    (R : ℕ) (out : G → Finset G → A → Prop) :=
  ∀ k (π : Order E H L k), CleanOrder E H L C R k π → ∃ a, Run E H L C out k π a

def order (ready : Ordered E H L C R out)
    (legal : ∀ k S a, out k S a → valid a) (k : G) : Spin valid :=
  draw (fun π : Order E H L k =>
    (event (CleanOrder E H L C R k π) (ready k π)).refine
      (fun a h => by obtain ⟨S,_,result⟩ := h; exact legal k S a result))

theorem order_mass (ready : Ordered E H L C R out)
    (legal : ∀ k S a, out k S a → valid a) (k : G) :
    (order ready legal k).mass = orderRate E H L C R k := by
  simp only [order,draw,Spin.refine,event_mass,orderRate]

def scan (ep : 0 < E.card) (hp : 0 < H.card) (ready : Ordered E H L C R out)
    (legal : ∀ k S a, out k S a → valid a) : Spin valid :=
  haveI : Nonempty ↥(E ×ˢ H) := (card_pos.mp (by rw [card_product]; exact Nat.mul_pos ep hp)).to_subtype
  draw (fun q : ↥(E ×ˢ H) => order ready legal (q.val.1+q.val.2))

theorem scan_mass (ep : 0 < E.card) (hp : 0 < H.card) (ready : Ordered E H L C R out)
    (legal : ∀ k S a, out k S a → valid a) :
    (scan ep hp ready legal).mass = packRate E H L C R := by
  simp only [scan,draw,order_mass,avg,Fintype.card_coe,card_product,Nat.cast_mul,packRate]
  rw [← sum_attach (E ×ˢ H)]
  rfl

end Spin

namespace Series
variable {I G J V : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Nonempty I] [DecidableEq J] [Fintype J] [DecidableEq V]
  {M : Matching I G} {x : I → G} {σ : Equiv.Perm G} {h : G}
  {X Y : Finset I} {Z E : Finset G} {ℓ B c p N L : ℕ}
  {f : ↥Z → I} {P : Series I G J V ℓ} {pay : Finset I → Prop}
  {r : G → J} {z : Append.Draw J Z}

theorem Realizable.orders (a : P.Realizable M x σ h X Y f pay)
    (rep : ∀ w ∈ E, Append.endpoint P.base z (r w) = w)
    (ep : 0 < E.card) (hp : 0 < M.holes.card)
    (enough : Fintype.card G ≤ N*L) (coverage : N ≤ 32*(B+1)*E.card)
    (limit : M.holes.card ≤ L*ℓ) (c p : ℕ) :
    Spin.Ordered E M.holes (P.marking M x σ h ∘ r) (sharing E r (P.allTags z) (clash P.seen))
      (radius B c p) (fun k S N' => Executed M N' x h k (X ∪ Y) ℓ (factor B c p*L) pay S
        (P.Selected M x σ h k f z r)) := by
  intro k π clean
  obtain ⟨S,run⟩ := clean_exists clean
  obtain ⟨ready,size⟩ := board_order rep ep hp clean run
  obtain ⟨N',exec⟩ := a.cap ready limit (lower_gain Fintype.card_pos enough coverage size)
  exact ⟨N',S,run,exec⟩

end Series
end ModularGame.Long
