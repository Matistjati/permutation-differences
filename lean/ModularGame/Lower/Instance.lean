import ModularGame.Lower.Moment
import Mathlib.Logic.Equiv.Fintype

/-!
# Certifying long reflected paths by returns to the deleted sources

A permutation is restricted by deleting its arcs at a specified set. We
translate lower bounds on return times in the full permutation into lengths
of the actual backward traces of the partial matching.
-/

open Finset ModularGame.Matching Function
noncomputable section
namespace ModularGame.Lower

/-- No positive visit to the forbidden set before the indicated time. -/
def Avoid {A : Type*} (F : A → A) (H : A → Prop) (s : A) (L : ℕ) : Prop :=
  ∀ j, 0 < j → j < L → ¬ H (F^[j] s)

/-- Compressing equal-length blocks of a walk. -/
theorem Avoid.expand {A B : Type*} {F : A → A} {G : B → B}
    {H : A → Prop} {K : B → Prop} {s : B} {L r : ℕ} (a : Avoid G K s L)
    (E : B → A) (hr : 0 < r) (block : ∀ y, F^[r] (E y) = E (G y))
    (inside : ∀ y, Avoid F H (E y) r) (base : ∀ y, H (E y) → K y) :
    Avoid F H (E s) (r*L) := by
  intro j hj low
  obtain ⟨q,hq⟩ : ∃ q, j = j%r + r*q := ⟨j/r, (Nat.mod_add_div j r).symm⟩
  have b : q < L := Nat.lt_of_mul_lt_mul_left
    (lt_of_le_of_lt (by omega : r*q ≤ j) low)
  have it : F^[r*q] (E s) = E (G^[q] s) := by
    rw [iterate_mul]
    exact (show Semiconj E G F^[r] from fun y => (block y).symm).iterate_right q s |>.symm
  have idj : F^[j] (E s) = F^[j%r] (E (G^[q] s)) := by
    calc
      _ = F^[j%r + r*q] (E s) := congrArg (fun n => F^[n] (E s)) hq
      _ = _ := by rw [iterate_add_apply,it]
  rw [idj]
  by_cases hz : j%r = 0
  · rw [hz,iterate_zero_apply]
    have pq : 0 < q := by
      by_contra! h
      rw [show q = 0 by omega, hz, mul_zero] at hq
      omega
    exact fun h => a q pq b (base _ h)
  · exact inside _ _ (by omega) (Nat.mod_lt j hr)

variable {G I : Type*} [AddCommGroup G]

/-- Reading a backward trace in a completed permutation. -/
theorem trace_return {M : Matching I G} {x : I → G} {L : List I} {s u h : G}
    (P : Equiv.Perm G) (old : ∀ i ∈ M.used, P (M.dest x i) = M.src i)
    (tr : M.Trace x h s L u) :
    M.Free ((fun p => P (h-p))^[L.length+1] s) := by
  induction tr with
  | @done u stop =>
    intro i hi he
    have e : M.dest x i = h-u := P.injective ((old i hi).trans he)
    exact stop i hi (by rw [head,e,sub_sub_cancel])
  | @step i hi L u tr ih =>
    rw [List.length_cons, iterate_succ_apply]
    dsimp only [head]
    rw [sub_sub_cancel,old i hi]
    exact ih

variable [Fintype G] [DecidableEq G]

/-- A zero-sum instance and a compatible state on which the best possible
choice of one pending label and two oriented holes costs at least L old arcs. -/
def Hard (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m d L : ℕ) : Prop :=
  ∃ (x : G → G) (M : Matching G G), (∑ i, x i) = 0 ∧ M.Valid x ∧
    M.holes.card = m ∧ (M.pending.image x).card = d ∧
    L ≤ best M x (M.pending.image x)

theorem Hard.weaken {m d L l : ℕ} (h : Hard G m d L) (le : l ≤ L) : Hard G m d l := by
  obtain ⟨x,M,hx,ok,hm,hd,hL⟩ := h
  exact ⟨x,M,hx,ok,hm,hd,le.trans hL⟩

theorem hard_of_returns {H : Finset G} (P : Equiv.Perm G) (r : G → G)
    (two : 1 < H.card) (sum : ∑ p ∈ H, (P.symm p - p) = ∑ p ∈ H, r p) {L : ℕ}
    (delay : ∀ s ∈ H, ∀ t ∈ H, s ≠ t → ∀ a ∈ H.image r,
      Avoid (fun p => P (a+s+t-p)) (· ∈ H) s L) :
    Hard G H.card (H.image r).card (L-1) := by
  let M : Matching G G := ⟨Hᶜ,id⟩
  let x (p : G) := if p ∈ H then r p else P.symm p - p
  have zero : ∑ i, x i = 0 := by
    have old : ∑ p ∈ Hᶜ, x p = ∑ p ∈ Hᶜ, (P.symm p - p) :=
      sum_congr rfl fun p hp => ite_eq_right (mem_compl.mp hp)
    have new : ∑ p ∈ H, x p = ∑ p ∈ H, r p :=
      sum_congr rfl fun p hp => ite_eq_left hp
    rw [← sum_add_sum_compl H x,new,old,← sum,sum_add_sum_compl, sum_sub_distrib]
    exact sub_eq_zero.mpr (P.symm.sum_comp id)
  have old (i : G) (hi : i ∈ M.used) : P (M.dest x i) = M.src i := by
    change P (i + x i) = i
    rw [show x i = P.symm i-i from ite_eq_right (mem_compl.mp hi),add_sub_cancel,
      Equiv.apply_symm_apply]
  have ok : M.Valid x := by
    refine ⟨fun _ _ _ _ h => h, ?_⟩
    intro i hi j hj e
    exact (old i hi).symm.trans ((congrArg P e).trans (old j hj))
  have mh : M.holes = H := by simp [M,holes]
  have mp : M.pending = H := by simp [M,pending]
  have support : M.pending.image x = H.image r := by
    rw [mp]
    exact image_congr (fun _ hp => ite_eq_left hp)
  refine ⟨x,M,zero,ok,by rw [mh],by rw [support],?_⟩
  rw [support]
  have ge (s : G) (hs : s ∈ M.holes) (t : G) (ht : t ∈ M.holes) (ne : s ≠ t)
      (a : G) (ha : a ∈ H.image r) : L-1 ≤ first M x a (s,t) := by
    obtain ⟨V,u,tr⟩ := trace_exists ok (mem_holes.mp hs) (a+s+t)
    have hit := mem_holes.mpr (trace_return P old tr)
    have ex : V.length = first M x a (s,t) := tr.length_eq ok (mem_holes.mp hs)
    rw [mh] at hs ht hit
    have ret : L ≤ V.length+1 := le_of_not_gt fun h =>
      delay s hs t ht ne a ha _ (by omega) h hit
    omega
  apply le_best (by rwa [mh]) ((card_pos.mp (by omega : 0 < H.card)).image r)
  intro a ha ⟨s,t⟩ hp
  obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp hp
  exact le_min (ge s hs t ht ne a ha) (ge t ht s hs ne.symm a ha)

variable [Fintype I]

/-- Holes and remaining occurrences may use any common indexing type. -/
theorem hard_indexed (P : Equiv.Perm G) {E : I → G} (inj : Injective E) (r : I → G)
    (two : 1 < Fintype.card I) (sum : ∑ i, (P.symm (E i) - E i) = ∑ i, r i)
    {L : ℕ} (delay : ∀ i j k, i ≠ j →
      Avoid (fun p => P (r k+E i+E j-p)) (· ∈ Set.range E) (E i) L) :
    Hard G (Fintype.card I) (univ.image r).card (L-1) := by
  let H := univ.image E
  let a := Function.extend E r (fun _ => 0)
  have he (i : I) : a (E i) = r i := inj.extend_apply r (fun _ => 0) i
  have hc : H.card = Fintype.card I := by rw [show H = univ.image E from rfl,card_image_of_injective _ inj, card_univ]
  have hi : H.image a = univ.image r := by
    unfold H
    rw [image_image]
    exact image_congr (fun i _ => he i)
  have total : ∑ p ∈ H, (P.symm p - p) = ∑ p ∈ H, a p := by
    unfold H
    rw [sum_image inj.injOn,sum_image inj.injOn,sum]
    exact sum_congr rfl fun i _ => (he i).symm
  rw [← hc, ← hi]
  apply hard_of_returns P a (by rwa [hc]) total
  intro s hs t ht hn x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  rw [hi] at hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  intro q hq hL hit
  obtain ⟨z,_,hz⟩ := mem_image.mp hit
  exact delay i j k (fun e => hn (congrArg E e)) q hq hL ⟨z,hz⟩

theorem hard_transport {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (e : A ≃+ G) (P : Equiv.Perm A) {E : I → A} (inj : Injective E) (r : I → A)
    (two : 1 < Fintype.card I) (sum : ∑ i, (P.symm (E i) - E i) = ∑ i, r i)
    {L : ℕ} (delay : ∀ i j k, i ≠ j →
      Avoid (fun p => P (r k+E i+E j-p)) (· ∈ Set.range E) (E i) L) :
    Hard G (Fintype.card I) (univ.image r).card (L-1) := by
  let Q : Equiv.Perm G := e.symm.toEquiv.trans (P.trans e.toEquiv)
  have q (z : A) : Q (e z) = e (P z) := by simp [Q]
  have back (z : A) : Q.symm (e z) = e (P.symm z) := by simp [Q]
  have supp : (univ.image (e ∘ r)).card = (univ.image r).card := by
    rw [← image_image,card_image_of_injective _ e.injective]
  rw [← supp]
  apply hard_indexed Q (e.injective.comp inj) (e ∘ r) two
  · simpa only [Function.comp_apply,back,map_sum,map_sub] using congrArg e sum
  intro i j k ne m hm hL hit
  let g (p : A) := P (r k + E i + E j - p)
  let f (p : G) := Q (e (r k) + e (E i) + e (E j) - p)
  have sc : Semiconj e g f := by
    intro z
    dsimp only [g,f]
    rw [← map_add, ← map_add, ← map_sub, q]
  obtain ⟨z,hz⟩ := hit
  exact delay i j k ne m hm hL ⟨z,e.injective (hz.trans (sc.iterate_right m (E i)).symm)⟩

end ModularGame.Lower
