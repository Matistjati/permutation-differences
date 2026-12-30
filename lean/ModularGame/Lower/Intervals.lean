import ModularGame.Lower.Digits

/-!
# Realizing the program in a cyclic group of prescribed order

Even states have a fixed layer code and store the scaled row and counter.
The intermediate state uses a different code and temporarily subtracts
the balancing correction. Both partial reflection tables extend together
to one permutation, independently of the reflection center.
-/
open Function
noncomputable section
namespace ModularGame.Lower
open Digits

structure Layout (P k : ℕ) where
  f : Program P k
  kind : Bank P k → Kind
  η : ℤ
  small : |η| ≤ (k:ℤ)
  first : f 0 = idle
  last : f 13 = idle

namespace Layout
variable {n P k : ℕ} (L : Layout P k)

def extra (a : Kind) := if a = 0 then L.η else 0
theorem extra_le (a : Kind) : |L.extra a| ≤ (k:ℤ) := by
  unfold extra
  split
  · exact L.small
  · simp

def typeOf (i : St) (v : Bank P k) := if i=13 then L.kind v else 1
def code (i : St) (v : Bank P k) : Code := (i,v.1.2,L.typeOf i v)
def row (i : St) (v : Bank P k) := times (L.f i).twice (v.1.1.val:ℤ)

theorem row_cast [NeZero P] (i : St) (v : Bank P k) :
    (L.row i v : ZMod P) = times (L.f i).twice v.1.1 := by
  unfold row times
  split <;> simp

variable [NeZero P] [NeZero k]

omit [NeZero k] in
theorem row_le (i : St) (v : Bank P k) :
    0 ≤ L.row i v ∧ L.row i v ≤ 2*(P:ℤ) := by
  have := v.1.1.val_lt
  unfold row times
  split <;> omega

theorem recover (i : St) (v w : Bank P k) (t : v.1.2=w.1.2)
    (u : L.row i v = L.row i w) (z : (v.2.val:ℤ) = w.2.val) : v=w := by
  apply Prod.ext _ (ZMod.val_injective k (by exact_mod_cast z))
  apply Prod.ext _ t
  apply ZMod.val_injective P
  unfold row times at u
  split at u <;> omega

def state (n : ℕ) (i : St) (v : Bank P k) : ZMod n :=
  addr n P k (even (L.code i v)) (L.row i v) v.2.val

def Signed (r : ℕ) := ↥(Set.Icc (-(r:ℤ)) (r:ℤ))
instance (r : ℕ) : Fintype (Signed r) := by unfold Signed; infer_instance

abbrev Read (P k : ℕ) := Code × Signed (2*P) × Signed (4*k)
abbrev Write (P k : ℕ) := St × Bank P k

def gate (c : Code) (u : ℤ) : Code :=
  (c.1,(L.f c.1).query (u : ZMod P) c.2.1,c.2.2)

omit [NeZero P] [NeZero k] in
theorem gate_inj (u : ℤ) : Injective (fun c => L.gate c u) := by
  rintro ⟨i,j,a⟩ ⟨i',j',a'⟩ e
  simp only [gate,Prod.mk.injEq] at e
  obtain ⟨rfl,h,rfl⟩ := e
  exact congrArg (fun x => (_,x,_)) (((L.f i).query (u : ZMod P)).injective h)

def readIn (n P k : ℕ) (a : Read P k) :=
  addr n P k (-even a.1) a.2.1.val a.2.2.val

def readOut (n : ℕ) (a : Read P k) :=
  addr n P k (odd (L.gate a.1 a.2.1.val)) a.2.1.val (a.2.2.val - L.extra a.1.2.2)

def writeIn (n : ℕ) (a : Write P k) :=
  addr n P k (-odd (L.code a.1 a.2)) (L.row a.1 a.2)
    (a.2.2.val + L.extra (L.typeOf a.1 a.2))

def writeOut (n : ℕ) (a : Write P k) :=
  L.state n (a.1+1) ((L.f a.1).post a.2)

omit [NeZero P] [NeZero k] in
theorem readIn_bound (a : Read P k) :
    Bound P k (-even a.1) a.2.1.val a.2.2.val := by
  have b := a.2.1.property
  have c := a.2.2.property
  simp only [Set.mem_Icc] at b c
  exact ⟨by rw [abs_neg]; exact even_bound _,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩

omit [NeZero P] [NeZero k] in
theorem readOut_bound (a : Read P k) :
    Bound P k (odd (L.gate a.1 a.2.1.val)) a.2.1.val (a.2.2.val - L.extra a.1.2.2) := by
  have b := a.2.1.property
  have c := a.2.2.property
  have d := abs_le.mp (L.extra_le a.1.2.2)
  simp only [Set.mem_Icc] at b c
  exact ⟨odd_bound _,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩

theorem state_bound (i : St) (v : Bank P k) :
    Bound P k (even (L.code i v)) (L.row i v) v.2.val := by
  have b := L.row_le i v
  have c := v.2.val_lt
  exact ⟨even_bound _,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩

theorem writeIn_bound (a : Write P k) :
    Bound P k (-odd (L.code a.1 a.2)) (L.row a.1 a.2)
      (a.2.2.val + L.extra (L.typeOf a.1 a.2)) := by
  have b := L.row_le a.1 a.2
  have c := a.2.2.val_lt
  have d := abs_le.mp (L.extra_le (L.typeOf a.1 a.2))
  exact ⟨by rw [abs_neg]; exact odd_bound _,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩


variable (room : Room n P k)
include room

theorem state_inj {i j : St} {v w : Bank P k} (e : L.state n i v = L.state n j w) :
    i=j ∧ v=w := by
  obtain ⟨a,b,c⟩ := digits room (L.state_bound i v) (L.state_bound j w) e
  have ac := even_inj a
  obtain ⟨rfl,d,_⟩ := (show i=j ∧ v.1.2=w.1.2 ∧ L.typeOf i v=L.typeOf j w by
    simpa only [code,Prod.mk.injEq] using ac)
  exact ⟨rfl,L.recover i v w d b c⟩

theorem read_ne_write (a : Read P k) (b : Write P k) :
    readIn n P k a ≠ L.writeIn n b := by
  intro e
  exact sep _ _ (neg_inj.mp (digits room (readIn_bound a) (L.writeIn_bound b) e).1)

theorem read_ne_state (a : Read P k) (i : St) (v : Bank P k) :
    L.readOut n a ≠ L.state n i v := by
  intro e
  exact sep _ _ (digits room (L.readOut_bound a) (L.state_bound i v) e).1.symm

def src (n : ℕ) := Sum.elim (readIn n P k) (L.writeIn n)
def dst (n : ℕ) := Sum.elim (L.readOut n) (L.writeOut n)

theorem src_inj : Injective (L.src n) := by
  rintro (a|a) (b|b) e
  · obtain ⟨c,u,v⟩ := digits room (readIn_bound a) (readIn_bound b) e
    exact congrArg Sum.inl (Prod.ext (even_inj (neg_inj.mp c))
      (Prod.ext (Subtype.ext u) (Subtype.ext v)))
  · exact (L.read_ne_write room a b e).elim
  · exact (L.read_ne_write room b a e.symm).elim
  · obtain ⟨c,u,v⟩ := digits room (L.writeIn_bound a) (L.writeIn_bound b) e
    have d := odd_inj (neg_inj.mp c)
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    simp only [code,Prod.mk.injEq] at d
    obtain ⟨rfl,t,r⟩ := d
    simp only [r,add_left_inj] at v
    exact congrArg Sum.inr (Prod.ext rfl (L.recover i x y t u v))

theorem dst_inj : Injective (L.dst n) := by
  rintro (a|a) (b|b) e
  · obtain ⟨c,u,v⟩ := digits room (L.readOut_bound a) (L.readOut_bound b) e
    have d := odd_inj c
    rw [u] at d
    have f := L.gate_inj b.2.1.val d
    rw [f] at v
    exact congrArg Sum.inl (Prod.ext f (Prod.ext (Subtype.ext u) (Subtype.ext (sub_left_inj.mp v))))
  · exact (L.read_ne_state room a _ _ e).elim
  · exact (L.read_ne_state room b _ _ e.symm).elim
  · have t := L.state_inj room (i:=a.1+1) (j:=b.1+1) (v:=(L.f a.1).post a.2) (w:=(L.f b.1).post b.2) e
    have g := add_right_cancel t.1
    have h := t.2
    rw [g] at h
    exact congrArg Sum.inr (Prod.ext g ((L.f b.1).post.injective h))

theorem install [NeZero n] : ∃ T : Equiv.Perm (ZMod n), ∀ a, T (L.src n a) = L.dst n a :=
  Equiv.Perm.exists_extending_pair _ _ (L.src_inj room) (L.dst_inj room)


omit room
variable {T : Equiv.Perm (ZMod n)} (ok : ∀ a, T (L.src n a) = L.dst n a)

omit [NeZero P] [NeZero k] in
theorem state_zero (n : ℕ) (y : ZMod P) (z : ZMod k) :
    L.state n 0 ((y,0),z) = addr n P k 0 y.val z.val := by
  have ne : (0:St) ≠ 13 := by decide
  simp [state,code,typeOf,ne,even,row,L.first,idle,times]

include ok
omit [NeZero P] [NeZero k] in
theorem missing (y : ZMod P) (z : ZMod k) :
    T.symm (L.state n 0 ((y,0),z)) - L.state n 0 ((y,0),z) =
    addr n P k (offset (L.kind ((y,0),z))) 0 (L.extra (L.kind ((y,0),z))) := by
  have h : T (L.writeIn n (13,((y,0),z))) = L.writeOut n (13,((y,0),z)) :=
    ok (.inr (13,((y,0),z)))
  have g : (13:St)+1=0 := by decide
  simp only [writeOut,g,L.last,idle,Equiv.refl_apply] at h
  rw [T.symm_apply_eq.mpr h.symm]
  simp [writeIn,code,typeOf,odd,row,L.last,idle,times,state_zero,addr_sub]

theorem two_steps {h Q : ℤ} (hb : 0 ≤ h ∧ h ≤ 2*(P:ℤ))
    (qb : -(k:ℤ) ≤ Q ∧ Q ≤ 3*(k:ℤ)) (i : St) (w : Bank P k) :
    ∃ a : Read P k,
      T (addr n P k 0 h Q - L.state n i w) = L.readOut n a ∧
      T (addr n P k 0 h Q - L.readOut n a) = L.state n (i+1) ((L.f i).run h w) := by
  let u : Signed (2*P) := ⟨h - L.row i w, by
    have := L.row_le i w
    simp only [Set.mem_Icc]; omega⟩
  let z : Signed (4*k) := ⟨Q - w.2.val, by
    have := w.2.val_lt
    simp only [Set.mem_Icc]; omega⟩
  let a : Read P k := (L.code i w,u,z)
  let v : Bank P k := ((w.1.1,(L.f i).query (u.val:ZMod P) w.1.2),w.2)
  have ty : L.typeOf i v = L.typeOf i w := by
    by_cases c : i = 13
    · simp [c,v,L.last,idle]
    · simp [typeOf,c]
  have code_eq : L.gate a.1 a.2.1.val = L.code i v :=
    Prod.ext rfl (Prod.ext rfl ty.symm)
  have h1 : addr n P k 0 h Q - L.state n i w = readIn n P k a := by
    rw [state,addr_sub,zero_sub]
    rfl
  have h2 : addr n P k 0 h Q - L.readOut n a = L.writeIn n (i,v) := by
    rw [readOut,code_eq,addr_sub,zero_sub,writeIn]
    change addr _ _ _ _ (h - (h - L.row i w)) (Q - (Q - w.2.val - L.extra (L.typeOf i w))) =
      addr _ _ _ _ (L.row i w) ((w.2.val:ℤ)+ L.extra (L.typeOf i v))
    rw [ty,sub_sub_cancel,←sub_add_eq_sub_sub,sub_sub_cancel]
  have h3 : (L.f i).post v = (L.f i).run h w := by
    simp only [Stage.run,v,u,Int.cast_sub,L.row_cast]
  refine ⟨a,?_,?_⟩
  · rw [h1]; exact ok (.inl a)
  · rw [h2,← h3]; exact ok (.inr (i,v))

include room in
theorem realizes {h Q : ℤ} (hb : 0 ≤ h ∧ h ≤ 2*(P:ℤ))
    (qb : -(k:ℤ) ≤ Q ∧ Q ≤ 3*(k:ℤ)) {H : ZMod n → Prop}
    (holes : ∀ p, H p → ∃ w, p = L.state n 0 w) :
    Realizes H (fun p => T (addr n P k 0 h Q - p)) (L.state n) L.f h := by
  constructor
  · intro i w
    obtain ⟨a,e,g⟩ := L.two_steps ok hb qb i w
    rw [e,g]
  · intro i w hx
    obtain ⟨a,e,_⟩ := L.two_steps ok hb qb i w
    obtain ⟨v,f⟩ := holes _ hx
    exact L.read_ne_state room a 0 v (e.symm.trans f)
  · intro i w ne hx
    obtain ⟨v,f⟩ := holes _ hx
    exact ne (L.state_inj room f).1

end Layout
end ModularGame.Lower
