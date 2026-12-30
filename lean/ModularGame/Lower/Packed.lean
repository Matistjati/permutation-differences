import ModularGame.Lower.Exact

/-!
# A densely packed cyclic realization

With the three factors coprime to one another and to 28, the entire
program fits in a product of the stage coordinate with the memory bank.
Every row doubling is invertible. No digit padding is needed.
-/
open Function
noncomputable section
namespace ModularGame.Lower.Packed
variable {P k : ℕ}

abbrev Phase := ZMod 28
abbrev Tape (P k : ℕ) := Phase × Bank P k
abbrev Input (P k : ℕ) := St × Bank P k

def pos (i : St) : Phase := (2*i.val:ℕ)
theorem pos_inj : Injective pos := by
  intro i j
  exact (by decide : ∀ i j, pos i = pos j → i=j) i j

theorem sep : ∀ i j, pos i ≠ pos j + 1 := by decide

variable (f : Program P k)

def scaled (i : St) (v : Bank P k) : Bank P k :=
  ((times (f i).twice v.1.1,v.1.2),v.2)

def out (i : St) (v : Bank P k) : Bank P k :=
  ((v.1.1,-(f i).query v.1.1 (-v.1.2)),v.2)

def state (i : St) (v : Bank P k) : Tape P k := (pos i,scaled f i v)

def src := Sum.elim (fun a : Input P k => (-pos a.1,a.2))
    (fun a : Input P k => (-(pos a.1+1),scaled f a.1 a.2))

def dst := Sum.elim (fun a : Input P k => (pos a.1+1,out f a.1 a.2))
    (fun a : Input P k => state f (a.1+1) ((f a.1).post a.2))

theorem out_inj (i : St) : Injective (out f i) := by
  rintro ⟨⟨y,j⟩,z⟩ ⟨⟨y',j'⟩,z'⟩ h
  simp only [out,Prod.mk.injEq,neg_inj] at h
  obtain ⟨⟨rfl,g⟩,rfl⟩ := h
  rw [neg_inj.mp (((f i).query y).injective g)]

variable (odd : Nat.Coprime 2 P)
include odd

theorem scale_inj (i : St) : Injective (scaled f i) := by
  have two : IsUnit (2 : ZMod P) := by simpa using (ZMod.isUnit_iff_coprime 2 P).mpr odd
  rintro ⟨⟨y,j⟩,z⟩ ⟨⟨y',j'⟩,z'⟩ h
  simp only [scaled,Prod.mk.injEq] at h
  obtain ⟨⟨eq,rfl⟩,rfl⟩ := h
  unfold times at eq
  split at eq
  · rw [two.mul_right_inj.mp eq]
  · rw [eq]

theorem state_inj (i : St) : Injective (state f i) :=
  fun _ _ e => scale_inj f odd i (Prod.mk.inj e).2

theorem src_inj : Injective (src f) := by
  rintro (⟨i,v⟩|⟨i,v⟩) (⟨j,w⟩|⟨j,w⟩) e <;>
    simp only [src,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,neg_inj,add_left_inj] at e
  · rw [pos_inj e.1,e.2]
  · exact (sep i j e.1).elim
  · exact (sep j i e.1.symm).elim
  · have eq := pos_inj e.1
    subst j
    rw [scale_inj f odd i e.2]

theorem dst_inj : Injective (dst f) := by
  rintro (⟨i,v⟩|⟨i,v⟩) (⟨j,w⟩|⟨j,w⟩) e <;>
    simp only [dst,state,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,add_left_inj] at e
  · have eq := pos_inj e.1
    subst j
    rw [out_inj f i e.2]
  · exact (sep (j+1) i e.1.symm).elim
  · exact (sep (i+1) j e.1).elim
  · have eq := add_right_cancel (pos_inj e.1)
    subst j
    rw [((f i).post.injective (scale_inj f odd (i+1) e.2))]

theorem install [NeZero P] [NeZero k] :
    ∃ T : Equiv.Perm (Tape P k), ∀ a, T (src f a) = dst f a :=
  Equiv.Perm.exists_extending_pair _ _ (src_inj f odd) (dst_inj f odd)

omit odd
variable {T : Equiv.Perm (Tape P k)} (ok : ∀ a, T (src f a) = dst f a)

theorem state_zero (first : f 0 = idle) (v : Bank P k) : state f 0 v = (0,v) := by
  simp [state,pos,scaled,first,idle,times]

include ok

theorem missing (first : f 0 = idle) (last : f 13 = idle) (v : Bank P k) :
    T.symm (state f 0 v) - state f 0 v = (1,0) := by
  have z : T (-(pos 13+1),scaled f 13 v) = state f (13+1) ((f 13).post v) :=
    ok (.inr (13,v))
  have g : (13:St)+1=0 := by decide
  simp only [g,last,idle,Equiv.refl_apply] at z
  rw [T.symm_apply_eq.mpr z.symm,state_zero f first,show -(pos 13+1)=1 by decide]
  simp [scaled,last,idle,times]


def center (h : ZMod P) (Q : ZMod k) : Tape P k := (0,((h,0),Q))
def mid (h : ZMod P) (Q : ZMod k) (i : St) (w : Bank P k) : Tape P k :=
  (pos i+1,out f i ((center h Q).2 - scaled f i w))

theorem first_step (h : ZMod P) (Q : ZMod k) (i : St) (w : Bank P k) :
    T (center h Q - state f i w) = mid f h Q i w := by
  have eq : center h Q - state f i w = src f (.inl (i,(center h Q).2 - scaled f i w)) :=
    Prod.ext (zero_sub _) rfl
  rw [eq]
  exact ok (.inl _)

theorem second_step (h : ZMod P) (Q : ZMod k) (i : St) (w : Bank P k) :
    T (center h Q - mid f h Q i w) = state f (i+1) ((f i).run h w) := by
  let v : Bank P k := ((w.1.1,(f i).query (h - times (f i).twice w.1.1) w.1.2),w.2)
  have eq : center h Q - mid f h Q i w = src f (.inr (i,v)) := by
    ext <;> simp [center,mid,src,out,scaled,v]
  rw [eq]
  exact ok (.inr (i,v))

theorem realizes (h : ZMod P) (Q : ZMod k) {H : Tape P k → Prop}
    (holes : ∀ p, H p → ∃ w, p = state f 0 w) :
    Realizes H (fun p => T (center h Q - p)) (state f) f h := by
  constructor
  · intro i w
    rw [first_step f ok,second_step f ok]
  · intro i w hx
    obtain ⟨v,e⟩ := holes _ hx
    rw [first_step f ok] at e
    exact sep 0 i (congrArg Prod.fst e.symm)
  · intro i w ne hx
    obtain ⟨v,e⟩ := holes _ hx
    exact ne (pos_inj (congrArg Prod.fst e))

omit ok
def label (P : ℕ) (z : ZMod k) : Tape P k := (0,((0,0),z))
theorem label_inj (P : ℕ) : Injective (label (k:=k) P) :=
  fun _ _ e => congrArg (fun w : Tape P k => w.2.2) e

def size (P k : ℕ) := 28 * (P*5*k)

instance size_nz [NeZero P] [NeZero k] : NeZero (size P k) := by unfold size; infer_instance

/-- CRT without assumptions on primality of the stage or row counts. -/
def crt (h₁ : Nat.Coprime P 5) (h₂ : Nat.Coprime (P*5) k)
    (h₃ : Nat.Coprime 28 (P*5*k)) : Tape P k ≃+ ZMod (size P k) :=
  ((AddEquiv.refl (ZMod 28)).prodCongr
    (((ZMod.chineseRemainder h₁).symm.toAddEquiv.prodCongr (AddEquiv.refl (ZMod k))).trans
      (ZMod.chineseRemainder h₂).symm.toAddEquiv)).trans (ZMod.chineseRemainder h₃).symm.toAddEquiv

variable {q t m d : ℕ} {U : Finset (ZMod P)} {B : Board U q}

theorem hard_marks [NeZero P] [NeZero q] [NeZero k]
    (C : Clock B k) (s : UniqueSums U) (A : Marks U t k m)
    (h₁ : Nat.Coprime P 5) (h₂ : Nat.Coprime (P*5) k) (h₃ : Nat.Coprime 28 (P*5*k))
    (hm : 1 < m) (div : 28 ∣ m) (r : Fin m → ZMod k)
    (support : (Finset.univ.image r).card = d) (sum : ∑ i, r i = 0) :
    Hard (ZMod (size P k)) m d (28*((q+2)*t) - 1) := by
  have odd : Nat.Coprime 2 P := (h₃.of_dvd_left (show 2 ∣ 28 by decide)).of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_right P 5) k)
  obtain ⟨T,ok⟩ := install (program C) odd
  refine marked_instance C s hm A (crt h₁ h₂ h₃) T (state (program C))
    (state_inj _ odd _) (label P ∘ r) ?_ ?_ ?_
  · rw [← Finset.image_image, Finset.card_image_of_injective _ (label_inj _),support]
  · simp only [missing _ ok (program_zero C) (program_last C)]
    have z : (m:Phase) = 0 := (ZMod.natCast_eq_zero_iff m 28).mpr div
    ext <;> simp [label,Prod.fst_sum,Prod.snd_sum,sum,z]
  · intro i j l
    have e : (label P ∘ r) l + state (program C) 0 (A.v i) + state (program C) 0 (A.v j) =
        center ((A.x i).val+(A.x j).val) (r l + A.z i + A.z j) := by
      ext <;> simp [label,state_zero _ (program_zero C),Marks.v,center]
    rw [e]
    exact realizes _ ok _ _ (fun _ ⟨i,hi⟩ => ⟨A.v i,hi.symm⟩)

end ModularGame.Lower.Packed
