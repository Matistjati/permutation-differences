import ModularGame.Operational.Greedy

/-!
# Operational endpoint sampling

Choose an endpoint and partner independently and scan the eligible
endpoints in a uniformly random order. The action after the scan
can be any verified continuation. In particular it need not compute
the width of an analysis prefix or any conflict count.
-/
open Finset
noncomputable section
namespace ModularGame.Operational
open Samples Endpoints Long

variable {G B : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  {valid : B → Prop} {E H S : Finset G} {L : G → Finset G} {C : Finset (G×G)}
  {k : G} {r : ℕ}

theorem asResult (sym : Mirror C)
    (run : Endpoints.Scan (Marks.graph E H L C k) (Marks.remain E H L k) S)
    (sp : 0 < S.card) : Marks.Result E H L C (E.card*H.card) k S := by
  obtain ⟨sub,holes,inj,clear,safe⟩ := Marks.safe run sym
  refine ⟨run,sub,holes,inj,clear,safe,?_⟩
  have large : 0 < 512*Fintype.card G := by positivity
  exact (show E.card*H.card ≤ 1+8*(E.card*H.card) by omega).trans
    ((Nat.le_mul_of_pos_left _ large).trans (Nat.le_mul_of_pos_right _ sp))

abbrev Action (E H : Finset G) (L : G → Finset G) (C : Finset (G×G)) (valid : B → Prop) :=
  ∀ k S, Endpoints.Scan (Marks.graph E H L C k) (Marks.remain E H L k) S → Spin valid

def order (act : Action E H L C valid) (k : G) : Spin valid :=
  Spin.draw (fun π : Equiv.Perm ↥(Marks.remain E H L k) => act k _ (takeAll_scan _ π))

def sweep (ep : 0 < E.card) (hp : 0 < H.card) (act : Action E H L C valid) :
    Spin valid :=
  haveI : Nonempty ↥(E ×ˢ H) :=
    (card_pos.mp (by rw [card_product]; exact Nat.mul_pos ep hp)).to_subtype
  Spin.draw (fun q : ↥(E ×ˢ H) => order act (q.val.1+q.val.2))

theorem order_mass (ep : 0 < E.card) (hp : 0 < H.card) (act : Action E H L C valid)
    (good : ∀ k S run, Marks.Result E H L C r k S → 1 ≤ (act k S run).mass)
    (sym : Mirror C) (k : G) : orderRate E H L C r k ≤ (order act k).mass := by
  by_cases hit : k ∈ Marks.good E H L C r
  · let A := Marks.remain E H L k
    let D := Marks.graph E H L C k
    have pos : 0 < A.card := Marks.positive ep hp hit
    have equal := shuffle_average (initial_size pos D)
      (front_size (A:=A) (z:=takeSize A D) (width_le pos _))
      (fun P => flag (P ∈ goodPrefixes A D))
    simp only [orderRate,CleanOrder,hit,true_and,firstSet]
    rw [equal]
    apply Samples.mono
    intro π
    obtain ⟨all,P,sub,early⟩ := takeAll_prefix D π (takeSize A D)
    by_cases keep : shuffle π (front A (takeSize A D)) ∈ goodPrefixes A D
    · obtain ⟨inside,holes,inj,clear,safe⟩ := Marks.safe all sym
      rw [flag,ite_eq_left keep]
      exact good _ _ _ ⟨all,inside,holes,inj,clear,safe,
        (Marks.packed_size ep hp hit keep early).trans
          (Nat.mul_le_mul_left _ (card_le_card sub))⟩
    rw [flag,ite_eq_right keep]
    exact (act _ _ _).nn
  simpa only [orderRate,CleanOrder,hit,false_and,flag,ite_false,Samples.constant]
    using (order act k).nn

theorem sweep_mass (ep : 0 < E.card) (hp : 0 < H.card) (act : Action E H L C valid)
    (good : ∀ k S run, Marks.Result E H L C r k S → 1 ≤ (act k S run).mass)
    (sym : Mirror C) : packRate E H L C r ≤ (sweep ep hp act).mass := by
  simp only [sweep,Spin.draw,avg,Fintype.card_coe,card_product,Nat.cast_mul,packRate]
  rw [← sum_attach (E ×ˢ H)]
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun _ _ => order_mass ep hp act good sym _)) (by positivity)

end ModularGame.Operational
