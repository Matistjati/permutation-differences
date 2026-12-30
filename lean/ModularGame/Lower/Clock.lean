import ModularGame.Lower.Selector
import ModularGame.Lower.Instance

/-!
# Routing an active tag through a long cycle

The two long cycles live on disjoint addresses. A marked row uses its
zero tag and two auxiliary tags outside these cycles. Advancing the last
coordinate only at an auxiliary tag removes the coprimality condition on
the cycle lengths.
-/
open Finset Function
noncomputable section
namespace ModularGame.Lower

variable {P q k : ℕ} {U : Finset (ZMod P)}

abbrev Addr (U : Finset (ZMod P)) (q : ℕ) := (U × Fin 3) ⊕ (Bool × ZMod q)

def tagKey (j : Tag) : Fin 3 ⊕ Bool :=
  if j = 0 then .inl 0 else if j = 1 then .inl 1 else if j = 3 then .inl 2
  else .inr (decide (j = 4))

theorem tagKey_inj : Injective tagKey := by
  intro i j
  exact (by decide : ∀ i j, tagKey i = tagKey j → i=j) i j

def armKey (s : Bool) : Fin 3 := if s then 2 else 1
theorem armKey_ne : ∀ s, armKey s ≠ 0 := by decide
theorem tagKey_arm : ∀ s, tagKey (arm s) = .inl (armKey s) := by decide
theorem tagKey_track : ∀ s, tagKey (track s) = .inr s := by decide

def key (slot : U ↪ ZMod q) (z : U × Tag) : Addr U q :=
  match tagKey z.2 with
  | .inl j => .inl (z.1,j)
  | .inr s => .inr (s,slot z.1)

theorem key_inj (slot : U ↪ ZMod q) : Injective (key slot) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simp only [key] at h
  cases e : tagKey i <;> cases f : tagKey j <;> rw [e,f] at h <;> simp only
    [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq,
      reduceCtorEq] at h
  · exact Prod.ext h.1 (tagKey_inj (by rw [e,f,h.2]))
  · exact Prod.ext h.2 (tagKey_inj (by rw [e,f,h.1]))

/-- An allocation of the two cycles with prescribed addresses for all
five tags of every marked row. -/
structure Board (U : Finset (ZMod P)) (q : ℕ) where
  slot : U ↪ ZMod q
  enc : Addr U q ↪ Cell P
  placed : ∀ x j, enc (key slot (x,j)) = (x.val,j)

theorem board_exists [NeZero P] [NeZero q] (enough : U.card ≤ q)
    (room : U.card * 3 + 2*q ≤ P*5) : Nonempty (Board U q) := by
  classical
  obtain ⟨s⟩ : Nonempty (U ↪ ZMod q) := Embedding.nonempty_of_card_le (by simpa [ZMod.card] using enough)
  obtain ⟨a⟩ : Nonempty (Addr U q ↪ Cell P) := Embedding.nonempty_of_card_le (by
    simp [Addr,Cell,Tag,ZMod.card,room])
  let g (z : U × Tag) : Cell P := (z.1.val,z.2)
  have ig : Injective g := fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair _ _ (a.injective.comp (key_inj s)) ig
  exact ⟨s,a.trans e.toEmbedding,fun x j => he (x,j)⟩

namespace Board

variable (B : Board U q)
def lane (s : Bool) (i : ZMod q) : Cell P := B.enc (.inr (s,i))

theorem mark (x : U) : B.enc (.inl (x,0)) = (x.val,0) := B.placed x 0

theorem aux (x : U) (s : Bool) : B.enc (.inl (x,armKey s)) = (x.val,arm s) := by
  simpa only [key,tagKey_arm] using B.placed x (arm s)

theorem start (x : U) (s : Bool) : B.lane s (B.slot x) = (x.val,track s) := by
  simpa only [lane,key,tagKey_track] using B.placed x (track s)

theorem not_mark (s : Bool) (i : ZMod q) (x : U) : B.lane s i ≠ (x.val,0) := by
  rw [← B.mark x]
  exact fun h => Sum.inr_ne_inl (B.enc.injective h)

theorem lane_inj {s t : Bool} {i j : ZMod q} (e : B.lane s i = B.lane t j) :
    s=t ∧ i=j := Prod.mk.inj (Sum.inr.inj (B.enc.injective e))

theorem lane_switch [NeZero P] {h : ZMod P} (sidon : UniqueSums U) (x : U) (act : active U h x)
    (i : ZMod q) (ne : i ≠ B.slot x) :
    switched U h (B.lane (sign h x) i) = B.lane (sign h x) i := by
  generalize he : B.lane (sign h x) i = z
  obtain ⟨y,j⟩ := z
  by_cases hy : active U h y
  · have keyval : key B.slot (⟨y,hy.1⟩,j) = .inr (sign h x,i) :=
      B.enc.injective ((B.placed ⟨y,hy.1⟩ j).trans he.symm)
    simp only [key] at keyval
    cases t : tagKey j with
    | inl v => rw [t] at keyval; contradiction
    | inr s =>
      rw [t] at keyval
      obtain ⟨rfl,eq⟩ := Prod.mk.inj (Sum.inr.inj keyval)
      have jt : j = track (sign h x) := tagKey_inj (t.trans (tagKey_track _).symm)
      rw [jt]
      exact switched_sameTrack sidon act (fun e => ne (eq.symm.trans (congrArg B.slot
        (Subtype.ext e))))
  · simp [switched,hy]

end Board

abbrev Bank (P k : ℕ) := Memory P (ZMod k)

def stepAddr : Addr U q → Addr U q
  | .inl t => .inl t
  | .inr (s,i) => .inr (s,i+1)

theorem stepAddr_inj : Injective (stepAddr (U:=U) (q:=q)) := by
  rintro (a|⟨a,i⟩) (b|⟨b,j⟩) e <;> simp [stepAddr] at e ⊢
  all_goals exact e

def stepAux (k : ℕ) : Addr U q → ZMod k
  | .inl (_,j) => if j = 0 then 0 else 1
  | .inr _ => 0

/-- A fixed permutation that advances the two long cycles. -/
structure Clock (B : Board U q) (k : ℕ) where
  tick : Equiv.Perm (Bank P k)
  step : ∀ a z, tick (B.enc a,z) = (B.enc (stepAddr a),z+stepAux k a)

theorem clock_exists [NeZero P] [NeZero q] [NeZero k] (B : Board U q) :
    Nonempty (Clock B k) := by
  let f (z : Addr U q × ZMod k) : Bank P k := (B.enc z.1,z.2)
  let g (z : Addr U q × ZMod k) : Bank P k := (B.enc (stepAddr z.1),z.2+stepAux k z.1)
  have hf : Injective f :=
    fun _ _ h => Prod.ext (B.enc.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hg : Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    have ij : i = j := stepAddr_inj (B.enc.injective a)
    subst j
    exact Prod.ext rfl (add_right_cancel b)
  obtain ⟨t,ht⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  exact ⟨t,fun a z => ht (a,z)⟩

namespace Clock

variable {B : Board U q} (C : Clock B k) {h : ZMod P}

def jump (h : ZMod P) (v : Bank P k) : Bank P k :=
  C.tick (switched U h v.1,v.2)

theorem tick_lane (s : Bool) (i : ZMod q) (z : ZMod k) :
    C.tick (B.lane s i,z) = (B.lane s (i+1),z) := by
  simpa only [Board.lane,stepAddr,stepAux,add_zero] using C.step (.inr (s,i)) z

theorem tick_mark (x : U) (z : ZMod k) :
    C.tick ((x.val,0),z) = ((x.val,0),z) := by
  have e := C.step (.inl (x,0)) z
  simpa [stepAddr,stepAux,B.mark] using e

theorem tick_aux (x : U) (s : Bool) (z : ZMod k) :
    C.tick ((x.val,arm s),z) = ((x.val,arm s),z+1) := by
  have e := C.step (.inl (x,armKey s)) z
  simpa [stepAddr,stepAux,B.aux,armKey_ne] using e

theorem enter (x : U) (hx : active U h x) (z : ZMod k) :
    C.jump h ((x.val,0),z) = (B.lane (sign h x) (B.slot x+1),z) := by
  simp only [jump,switched_own hx,rotate_zero,← B.start x,C.tick_lane]

theorem leave (x : U) (hx : active U h x) (z : ZMod k) :
    C.jump h (B.lane (sign h x) (B.slot x),z) = ((x.val,arm (sign h x)),z+1) := by
  simp only [jump,B.start,switched_own hx,rotate_track,C.tick_aux]

theorem back (x : U) (hx : active U h x) (z : ZMod k) :
    C.jump h ((x.val,arm (sign h x)),z) = ((x.val,0),z) := by
  simp only [jump,switched_own hx,rotate_arm,C.tick_mark]

variable [NeZero P] [NeZero q]

omit [NeZero q] in
theorem run (sidon : UniqueSums U) (x : U) (hx : active U h x) (z : ZMod k)
    (j : ℕ) (lo : 0 < j) (hi : j ≤ q) :
    (C.jump h)^[j] ((x.val,0),z) = (B.lane (sign h x) (B.slot x+j),z) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [iterate_succ_apply']
    by_cases hj : j=0
    · simp [hj,C.enter x hx]
    have ne : B.slot x + j ≠ B.slot x := by
      intro e
      have e' : (j : ZMod q) = 0 := add_left_cancel (e.trans (add_zero _).symm)
      have dd := (ZMod.natCast_eq_zero_iff j q).mp e'
      have b := Nat.le_of_dvd (show 0 < j by omega) dd
      omega
    rw [ih (by omega) (by omega)]
    simp only [jump,B.lane_switch sidon x hx _ ne,C.tick_lane,Nat.cast_succ,add_assoc]

theorem turn (sidon : UniqueSums U) (x : U) (hx : active U h x) (z : ZMod k) :
    (C.jump h)^[q+1] ((x.val,0),z) = ((x.val,arm (sign h x)),z+1) := by
  rw [iterate_succ_apply',C.run sidon x hx z q (NeZero.pos q) le_rfl]
  simpa using C.leave x hx z

theorem loop (sidon : UniqueSums U) (x : U) (hx : active U h x) (z : ZMod k) :
    (C.jump h)^[q+2] ((x.val,0),z) = ((x.val,0),z+1) := by
  rw [iterate_succ_apply',C.turn sidon x hx z,C.back x hx]

end Clock

variable {t : ℕ}

def Marked (U : Finset (ZMod P)) (ρ : ZMod k →+* ZMod t) (v : Bank P k) : Prop :=
  (∃ x : U, v.1 = (x.val,0)) ∧ ρ v.2 = 0

theorem avoid_add_one (ρ : ZMod k →+* ZMod t) (z : ZMod k) (start : ρ z = 0) :
    Avoid (fun w : ZMod k => w+1) (fun w => ρ w = 0) z t := by
  intro j hj low e
  have it : (fun w : ZMod k => w+1)^[j] z = z + j := by
    clear e hj low
    induction j with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply',ih,Nat.cast_succ]; simp [add_assoc]
  rw [it,map_add,start,zero_add,map_natCast,ZMod.natCast_eq_zero_iff] at e
  exact (not_le_of_gt low) (Nat.le_of_dvd hj e)

theorem Clock.delay [NeZero P] [NeZero q] {B : Board U q} (C : Clock B k)
    {h : ZMod P} (sidon : UniqueSums U) (x : U) (hx : active U h x)
    (ρ : ZMod k →+* ZMod t) (z : ZMod k) (hz : ρ z = 0) :
    Avoid (C.jump h) (Marked U ρ) ((x.val,0),z) ((q+2)*t) := by
  refine (avoid_add_one ρ z hz).expand (fun w => ((x.val,0),w))
    (by omega) (C.loop sidon x hx) ?_ (fun _ hz => hz.2)
  intro w j hj low
  by_cases le : j ≤ q
  · rw [C.run sidon x hx w j hj le]
    rintro ⟨⟨y,e⟩,_⟩
    exact B.not_mark _ _ y e
  · rw [show j=q+1 by omega,C.turn sidon x hx]
    rintro ⟨⟨_,e⟩,_⟩
    exact arm_ne_zero _ (Prod.mk.inj e).2

end ModularGame.Lower
