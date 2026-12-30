import ModularGame.BlockRun

/-!
# A schedule of blocks

Keep the first three quarters of the remaining prefix, rounded down.
This inserts at most one quarter of the current number of holes when
at least four holes are to be left at the end.
-/
open Finset
noncomputable section
namespace ModularGame.Block
open Matching Few Levels

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] {x : I → G} {w r b t k : ℕ}

def next (k : ℕ) := 3*k/4

def last (x : I → G) (k : ℕ) := pref x k \ pref x (next k)

def unitCost (n w r : ℕ) := 64*n*w + 2*(512*n*w*r)*w

def Controlled (x : I → G) (t b r : ℕ) :=
  ∀ k, 0 < k → k ≤ t →
    ∃ B, 0 < B ∧ (∀ v, freq (pref x k) x v ≤ B) ∧ B * Fintype.card G ≤ r*(b+k)^2

inductive Schedule (x : I → G) (w r : ℕ) : ℕ → Matching I G → Matching I G → ℕ → ℕ → Prop
  | done {M : Matching I G} : Schedule x w r 0 M M 0 0
  | stage {M Q N : Matching I G} {k c l z : ℕ} (pos : 0 < k)
      (one : Run x (last x k) w r M Q c)
      (later : Schedule x w r (next k) Q N l z) :
      Schedule x w r k M N (1+l) (c+z)

omit [AddCommGroup G] [Fintype G] in
theorem last_size (x : I → G) (le : k ≤ Fintype.card I) :
    (last x k).card + next k = k := by
  have sm : next k ≤ k := by unfold next; omega
  rw [last,card_sdiff_of_subset (pref_mono x sm),pref_card,pref_card,
    min_eq_left le,min_eq_left (sm.trans le),Nat.sub_add_cancel sm]

theorem schedule {k : ℕ} {M : Matching I G} (ok : M.Valid x)
    (size : Fintype.card I + b = Fintype.card G) (large : 4 ≤ b)
    (big : Fintype.card G < 2^w) (wl : 16 ≤ w) (rp : 0 < r)
    (control : Controlled x t b r) (le : t ≤ Fintype.card I)
    (small : k ≤ t) (pending : M.pending = pref x k) :
    ∃ N l z, Schedule x w r k M N l z ∧ N.Valid x ∧ N.used = univ ∧
      (l:ℝ) ≤ credit 4 k ∧ z ≤ l * unitCost (Fintype.card G) w r := by
  by_cases zero : k = 0
  · subst k
    have empty : pref x 0 = ∅ := card_eq_zero.mp (by simp [pref_card])
    have all : M.used = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra miss
      have mem := mem_pending.mpr miss
      rw [pending,empty] at mem
      exact notMem_empty _ mem
    exact ⟨M,0,0,.done,ok,all,by simp [credit],Nat.zero_le _⟩
  have pos := Nat.pos_of_ne_zero zero
  have less : next k < k := by unfold next; omega
  have sz := last_size x (small.trans le)
  have length : M.holes.card = b+k := by
    have e : M.pending.card = k := by rw [pending,pref_card,min_eq_left (small.trans le)]
    rw [Matching.pending,card_compl] at e
    rw [ok.card_holes]
    have := card_le_univ M.used
    omega
  have quarter : 4*(last x k).card ≤ M.holes.card := by
    unfold next at sz
    omega
  obtain ⟨B,bp,freqs,peak⟩ := control k pos small
  have cap (v : G) : freq (last x k) x v ≤ B := (freq_mono sdiff_subset x v).trans (freqs v)
  have fresh : Disjoint M.used (last x k) := by
    apply disjoint_left.mpr
    intro i hi here
    exact mem_pending.mp (pending.symm ▸ (mem_sdiff.mp here).1) hi
  obtain ⟨Q,c,one,valid,used,cost⟩ :=
    run ok (by omega) big wl cap bp rp quarter (by rwa [length]) fresh
  have left : Q.pending = pref x (next k) := by
    have sub := pref_mono x less.le
    ext i
    have h : i ∈ M.used ↔ i ∉ pref x k := by rw [← pending]; simp [mem_pending]
    have h' : i ∈ pref x (next k) → i ∈ pref x k := fun hi => sub hi
    rw [mem_pending,used,mem_union,h,last,mem_sdiff]
    tauto
  obtain ⟨N,l,z,later,final,all,count,work⟩ :=
    schedule valid size large big wl rp control le (less.le.trans small) left
  refine ⟨N,_,_,.stage pos one later,final,all,?_,?_⟩
  · have step := pay (a:=4) (p:=1) pos (show next k + (last x k).card = k by omega)
      (by unfold next at sz; omega)
    rw [Nat.cast_add]
    exact (add_le_add le_rfl count).trans step
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add cost work
termination_by k
decreasing_by exact less

end ModularGame.Block
