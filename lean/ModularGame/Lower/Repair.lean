import ModularGame.Lower.ShortPlan

/-!
# Sharp recourse for two holes

The upper bound uses the shorter of the two reflected paths. For the
converse, deleting the single jump from a completed matching forces a run
of q consecutive unit sources. This avoids separate cycle enumeration.
-/
open Finset ModularGame.Matching Function
noncomputable section
namespace ModularGame.Lower

section
variable {I G : Type*} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
    [Fintype I] [Fintype G] {M : Matching I G} {x : I → G} {i : I}

/-- For a fixed label its destination changes exactly when its source changes. -/
def moves (M : Matching I G) (v : I → G) := (M.used.filter fun j => M.src j ≠ v j).card

/-- Either first label admits a repair and a forced completion with no further changes. -/
theorem repair_upper (ok : M.Valid x) (card : Fintype.card I = Fintype.card G)
    (zero : ∑ j, x j = 0) (two : M.holes.card = 2) (hi : i ∉ M.used) :
    ∃ (N : Matching I G) (p q : I ≃ G), N.Valid x ∧ N.used = insert i M.used ∧
      (∀ j, q j-p j=x j) ∧ (∀ j ∈ N.used, p j=N.src j) ∧
      moves M N.src = moves M p ∧ moves M p ≤ (Fintype.card G-2)/2 := by
  obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp (by omega : 1 < M.holes.card)
  have pair : (s,t) ∈ M.holes.offDiag := mem_offDiag.mpr ⟨hs,ht,st⟩
  let z := choosePair M x i (s,t)
  let N := M.draw x i z
  have good : N.Valid x := (draw_exec ok hi (choosePair_mem pair x i)).valid ok
  have nu : N.used = insert i M.used := rfl
  have pend : N.pending.card = 1 := by
    rw [good.pending_holes card,draw_holes ok hi (choosePair_mem pair x i),two]
  obtain ⟨l,hl⟩ := card_eq_one.mp pend
  obtain ⟨p,q,d,ret⟩ := good.finish card hl zero
  have eq : moves M N.src = moves M p := by
    unfold moves
    congr 1
    exact filter_congr (fun j hj => by rw [(ret _ (nu.symm ▸ mem_insert_of_mem hj)).1])
  refine ⟨N,p,q,good,nu,d,fun j hj => (ret j hj).1,eq,?_⟩
  have sub : (M.used.filter fun j => M.src j ≠ N.src j) ⊆ M.path x (x i+z.1+z.2) z.1 := by
    intro j hj
    obtain ⟨used,ne⟩ := mem_filter.mp hj
    have ji : j ≠ i := fun e => hi (e ▸ used)
    refine mem_path.mpr ⟨used,?_⟩
    by_contra miss
    apply ne
    change M.src j = (M.extend x (x i+z.1+z.2) z.1 z.2 i).src j
    rw [(extend_old ji).1,(flip_of_miss miss).1]
  have low : moves M N.src ≤ M.toll x i z := card_le_card sub
  have short := twice_short_le ok pair (x i)
  rw [← toll_choosePair] at short
  change 2*M.toll x i z ≤ M.used.card at short
  rw [ok.card_holes] at two
  omega

end

namespace Repair
variable {n : ℕ}

def half (n : ℕ) := n/2
def quarter (n : ℕ) := half n/2
def firstHole (n : ℕ) := ((quarter n:ℕ) : ZMod n)
def jump (n : ℕ) := ((half n+quarter n:ℕ) : ZMod n)

def blocks (n l : ℕ) := (range l ∪ Ico (half n) (half n+quarter n)).image
  (fun t : ℕ => (t : ZMod n))

def units (n : ℕ) := blocks n (half n-quarter n)
def old (n : ℕ) := blocks n (quarter n)

def labels (n : ℕ) (i : ZMod n) :=
  (if i ∈ units n then (1:ZMod n) else 0) + if i=jump n then -(half n:ZMod n) else 0

def state (n : ℕ) [NeZero n] : Matching (ZMod n) (ZMod n) := ⟨{firstHole n,jump n}ᶜ,id⟩

variable (big : 4 ≤ n)
include big

theorem bounds : 2 ≤ half n ∧ 1 ≤ quarter n ∧ half n+quarter n < n ∧
    quarter n ≤ half n-quarter n ∧ half n-quarter n ≤ quarter n + 1 := by
  unfold quarter half
  omega

variable [NeZero n]

omit [NeZero n] in
theorem first_val : (firstHole n).val = quarter n := by
  have := bounds big
  exact ZMod.val_natCast_of_lt (by omega)
omit [NeZero n] in
theorem jump_val : (jump n).val = half n+quarter n :=
  ZMod.val_natCast_of_lt (bounds big).2.2.1

theorem pending_two : (state n).pending.card = 2 := by
  have ne : firstHole n ≠ jump n := by
    intro e
    have f := congrArg ZMod.val e
    rw [first_val big,jump_val big] at f
    have := bounds big
    omega
  simp [state,pending,ne]

theorem used_iff (i : ZMod n) : i ∈ (state n).used ↔
    i.val ≠ quarter n ∧ i.val ≠ half n+quarter n := by
  have j := jump_val big
  have f := first_val big
  simp only [state,mem_compl,mem_insert,mem_singleton,not_or]
  conv_rhs => rw [← j,← f]
  simp only [ne_eq,(ZMod.val_injective n).eq_iff]

omit [NeZero n] in
theorem blocks_size {l : ℕ} (le : l ≤ half n) : (blocks n l).card = l+quarter n := by
  have h := bounds big
  have dis : Disjoint (range l) (Ico (half n) (half n+quarter n)) := by
    rw [disjoint_left]
    intro t ht ht'
    exact (mem_range.mp ht).not_ge ((mem_Ico.mp ht').1.trans' le)
  have small (i : ℕ) (hi : i ∈ range l ∪ Ico (half n) (half n+quarter n)) :
      ((i : ZMod n)).val = i :=
    ZMod.val_natCast_of_lt (by simp only [mem_union,mem_range,mem_Ico] at hi; omega)
  rw [blocks,card_image_of_injOn,card_union_of_disjoint dis,card_range,Nat.card_Ico]
  · omega
  · intro i hi j hj eq
    dsimp only at eq
    rw [← small i hi,← small j hj,eq]


theorem blocks_iff {l : ℕ} (le : l ≤ half n) (i : ZMod n) : i ∈ blocks n l ↔
    i.val < l ∨ half n ≤ i.val ∧ i.val < half n+quarter n := by
  have h := bounds big
  simp only [blocks,mem_image,mem_union,mem_range,mem_Ico]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rwa [ZMod.val_natCast_of_lt (by omega : j<n)]
  · exact fun g => ⟨i.val,g,ZMod.natCast_zmod_val i⟩

theorem old_iff (i : ZMod n) : i ∈ old n ↔
    i.val < quarter n ∨ half n ≤ i.val ∧ i.val < half n+quarter n :=
  blocks_iff big (by unfold quarter; omega) i

theorem units_iff (i : ZMod n) : i ∈ units n ↔
    i.val < half n-quarter n ∨ half n ≤ i.val ∧ i.val < half n+quarter n :=
  blocks_iff big (Nat.sub_le _ _) i

theorem old_eq : old n = (state n).used ∩ units n := by
  ext i
  rw [mem_inter,old_iff big,units_iff big,used_iff big]
  unfold quarter
  omega

omit [NeZero n] in
theorem units_size : (units n).card = half n := by
  rw [units,blocks_size big (Nat.sub_le _ _)]
  unfold quarter
  omega

theorem zero : ∑ i, labels n i = 0 := by
  unfold labels
  rw [sum_add_distrib,← sum_filter]
  simp [units_size big]

theorem dest_value {i : ZMod n} (hi : i ∈ (state n).used) :
    ((state n).dest (labels n) i).val = i.val + if i ∈ old n then 1 else 0 := by
  have neq : i ≠ jump n := by
    intro e
    exact (used_iff big i).mp hi |>.2 (e ▸ jump_val big)
  have oldunit : i ∈ old n ↔ i ∈ units n := by simp [old_eq big,hi]
  simp only [dest,labels,ite_eq_right neq,add_zero,← oldunit]
  change (i + _).val = _
  split
  next h =>
    have le := (old_iff big i).mp h
    have := bounds big
    simpa using ZMod.val_natCast_of_lt (show i.val+1<n by omega)
  · simp

theorem valid : (state n).Valid (labels n) := by
  refine ⟨fun _ _ _ _ h => h,?_⟩
  intro i hi j hj eq
  have d := congrArg ZMod.val eq
  rw [dest_value big hi,dest_value big hj] at d
  simp only [old_iff big] at d
  have a := (used_iff big i).mp hi
  have b := (used_iff big j).mp hj
  apply ZMod.val_injective n
  split at d <;> split at d <;> omega


def arc (n : ℕ) (a : ZMod n) := (range (half n)).image (fun j : ℕ => a+j)

omit big [NeZero n] in
theorem arc_size (a : ZMod n) : (arc n a).card = half n := by
  rw [arc,card_image_of_injOn,card_range]
  intro i hi j hj eq
  have g : (i:ZMod n)=j := add_left_cancel eq
  have vi := mem_range.mp hi
  have vj := mem_range.mp hj
  unfold half at vi vj
  exact (ZMod.val_natCast_of_lt (by omega : i<n)).symm.trans
    ((congrArg ZMod.val g).trans (ZMod.val_natCast_of_lt (by omega)))

omit big [NeZero n] in
theorem separation (a u v : ZMod n) (hu : u ∈ arc n a) (hv : v ∈ arc n a) :
    u+half n ≠ v := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  intro eq
  rw [add_assoc,← Nat.cast_add] at eq
  have g := congrArg ZMod.val (add_left_cancel eq)
  have vi := mem_range.mp hi
  have vj := mem_range.mp hj
  unfold half at *
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at g
  omega

variable {p q : Equiv.Perm (ZMod n)}
    (full : ∀ i, q i-p i = labels n i)
include full

theorem jump_eq : p (jump n) = q (jump n) + half n := by
  have no : jump n ∉ units n := by rw [units_iff big,jump_val big]; omega
  have h := full (jump n)
  simp [labels,no] at h
  exact eq_add_of_sub_eq' (by simpa using congrArg Neg.neg h)

theorem forced {j : ℕ} (hj : j < half n) : ∃ i ∈ units n, p i = q (jump n)+j ∧ i ≠ jump n := by
  have place (l : ℕ) (hl : l < half n)
      (stop : ∀ i, p i = q (jump n)+l → i ≠ jump n → q i ≠ p i) :
      ∃ i ∈ units n, p i = q (jump n)+l ∧ i ≠ jump n := by
    obtain ⟨i,eq⟩ := p.surjective (q (jump n)+l)
    have ne : i ≠ jump n := by
      intro e
      rw [e,jump_eq big full] at eq
      have h := congrArg ZMod.val (add_left_cancel eq)
      have g : half n<n := by unfold half; omega
      rw [ZMod.val_natCast_of_lt g,ZMod.val_natCast_of_lt (hl.trans g)] at h
      omega
    refine ⟨i,?_,eq,ne⟩
    by_contra no
    apply stop i eq ne
    apply sub_eq_zero.mp
    rw [full]
    simp [labels,no,ne]
  induction j with
  | zero =>
    apply place _ hj
    intro i eq ne fixed
    exact ne (q.injective (by simpa using fixed.trans eq))
  | succ j ih =>
    obtain ⟨k,hk,hp,kn⟩ := ih (by omega)
    have g := full k
    simp only [labels,ite_eq_left hk,ite_eq_right kn,add_zero] at g
    apply place _ hj
    intro i eq _ fixed
    have same : i=k := by
      apply q.injective
      rw [fixed,eq,sub_eq_iff_eq_add.mp g,hp,Nat.cast_succ]
      abel
    subst i
    rw [fixed,sub_self] at g
    have v := ZMod.val_natCast_of_lt (show 1<n by omega)
    rw [Nat.cast_one,← g,ZMod.val_zero] at v
    omega

theorem forced_arc : arc n (q (jump n)) = (units n).image p := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,e,_⟩ := forced big full (mem_range.mp hj)
    exact mem_image.mpr ⟨i,hi,e⟩
  · rw [card_image_of_injective _ p.injective,arc_size,units_size big]

omit full


theorem meets (a : ZMod n) : (old n ∩ arc n a).card ≤ quarter n := by
  let r (i : ZMod n) := if i.val < half n then i.val else i.val-half n
  have limit (i : ZMod n) (hi : i ∈ old n ∩ arc n a) : r i < quarter n := by
    have := (old_iff big i).mp (mem_inter.mp hi).1
    unfold r
    unfold quarter at *
    split <;> omega
  have never (i j : ZMod n) (hi : i ∈ old n ∩ arc n a) (hj : j ∈ old n ∩ arc n a)
      (g : i.val+half n = j.val) : False := by
    apply separation a i j (mem_inter.mp hi).2 (mem_inter.mp hj).2
    simpa using congrArg (fun t : ℕ => (t : ZMod n)) g
  have inj : Set.InjOn r (↑(old n ∩ arc n a) : Set (ZMod n)) := by
    intro i hi j hj eq
    unfold r at eq
    split at eq <;> split at eq
    · exact ZMod.val_injective n eq
    · exact (never i j hi hj (by omega)).elim
    · exact (never j i hj hi (by omega)).elim
    · exact ZMod.val_injective n (by omega)
  rw [← card_image_of_injOn inj]
  refine (card_le_card (t:=range (quarter n)) ?_).trans_eq (card_range _)
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (limit i hi)

omit big in
theorem one_hole (a : ZMod n) : ((state n).pending ∩ arc n a).card ≤ 1 := by
  have diff : firstHole n + half n = jump n := by simp [jump,firstHole,add_comm]
  apply card_le_one.mpr
  intro u hu v hv
  simp only [state,pending,compl_compl,mem_inter,mem_insert,mem_singleton] at hu hv
  rcases hu with ⟨rfl|rfl,h⟩ <;> rcases hv with ⟨rfl|rfl,g⟩
  · rfl
  · exact (separation a _ _ h g diff).elim
  · exact (separation a _ _ g h diff).elim
  · rfl

include full in
theorem cost : (n-2)/2 ≤ moves (state n) p := by
  let D := (state n).used.filter (fun i => (state n).src i ≠ p i)
  let Y := arc n (q (jump n))
  let B := old n ∩ Y
  let X := (state n).used ∩ Y
  have e : old n ∩ X = B := by
    ext i
    simp only [X,B,old_eq big,mem_inter,and_assoc]
    tauto
  have ui : Y ⊆ X ∪ ((state n).pending ∩ Y) := by
    intro i hi
    by_cases h : i ∈ (state n).used
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hi⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_pending.mpr h,hi⟩)
  have size := (card_le_card ui).trans (card_union_le _ _)
  have h1 : ((state n).pending ∩ Y).card ≤ 1 := one_hole _
  have sY : Y.card = half n := arc_size _
  have cap : B.card ≤ quarter n := meets big _
  have hO : (old n).card = quarter n+quarter n := blocks_size big (by unfold quarter; omega)
  have lower := card_union_add_card_inter (old n) X
  rw [e] at lower
  have sub : old n ∪ X ⊆ D ∪ B := by
    intro i hi
    have inM : i ∈ (state n).used :=
      (mem_union.mp hi).elim (fun h => (mem_inter.mp (old_eq big ▸ h : i ∈ (state n).used ∩ units n)).1)
        (fun h => (mem_inter.mp h).1)
    by_cases fixed : i=p i
    · have h : i ∈ Y ↔ i ∈ units n := by
        unfold Y
        rw [forced_arc big full]
        constructor
        · intro y
          obtain ⟨j,hj,g⟩ := mem_image.mp y
          exact (p.injective (g.trans fixed)) ▸ hj
        · intro h
          exact mem_image.mpr ⟨i,h,fixed.symm⟩
      apply mem_union_right
      unfold B
      rw [mem_inter,old_eq big,mem_inter]
      rw [old_eq big] at hi
      have t := mem_union.mp hi
      rcases t with t|t
      · exact ⟨mem_inter.mp t,h.mpr (mem_inter.mp t).2⟩
      · exact ⟨⟨inM,h.mp (mem_inter.mp t).2⟩,(mem_inter.mp t).2⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨inM,fixed⟩)
  have upper := (card_le_card sub).trans (card_union_le _ _)
  change _ ≤ D.card
  unfold half at *
  omega

end Repair


/-- The same explicit partial state forces the sharp number of moves in
all completions and all possible first repairs, with no restriction on
how those repairs are found. -/
theorem repair_lower {n : ℕ} [NeZero n] (big : 4 ≤ n) :
    ∃ (x : ZMod n → ZMod n) (M : Matching (ZMod n) (ZMod n)),
      (∑ i, x i) = 0 ∧ M.Valid x ∧ M.holes.card = 2 ∧
      (∀ p q : Equiv.Perm (ZMod n), (∀ i, q i-p i=x i) → (n-2)/2 ≤ moves M p) ∧
      (∀ i ∉ M.used, ∀ N : Matching (ZMod n) (ZMod n),
        N.Valid x → N.used = insert i M.used → (n-2)/2 ≤ moves M N.src) := by
  have two := Repair.pending_two big
  refine ⟨Repair.labels n,Repair.state n,Repair.zero big,Repair.valid big,?_,
    fun _ _ h => Repair.cost big h,?_⟩
  · rw [← (Repair.valid big).pending_holes rfl,two]
  intro i hi N ok nu
  have count : N.pending.card = 1 := by
    rw [pending,card_compl,nu,card_insert_of_notMem hi]
    rw [pending,card_compl] at two
    omega
  obtain ⟨l,hl⟩ := card_eq_one.mp count
  obtain ⟨p,q,d,ret⟩ := ok.finish rfl hl (Repair.zero big)
  have eq : moves (Repair.state n) N.src = moves (Repair.state n) p := by
    unfold moves
    congr 1
    exact filter_congr (fun j hj => by rw [(ret _ (nu.symm ▸ mem_insert_of_mem hj)).1])
  rw [eq]
  exact Repair.cost big d

end ModularGame.Lower
