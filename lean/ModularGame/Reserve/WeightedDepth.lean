import ModularGame.Reserve.Every

/-!
# Weighted charges for the coset recursion

The root is at level zero. The profile of a call is the sum of the
local budgets at each relative depth. The recursive constructor below
keeps the original coset data, child reports and continuation policy.
Each local budget can therefore be multiplied by the number of tables
on the active chain, independently of the child answers.
-/
open Finset
noncomputable section
namespace ModularGame.WeightedDepth
open Reserve Adaptive

def scale (n Λ : ℕ) := 2*(n:ℝ)*fifth n*(Λ:ℝ)^26

def prepend (n Λ : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => nodeCap n (rounded n) Λ
  | i+1 => f i

def weighted (j : ℕ) (v : ℕ → ℝ) :=
  ∑ i ∈ range j, ((i:ℝ)+1)*v i

structure Bound (j n Λ : ℕ) (r : Report) (v : ℕ → ℝ) : Prop where
  paid : r.pay ≤ ∑ i ∈ range j, v i
  nn : ∀ i, 0 ≤ v i
  level : ∀ i, v i ≤ scale n Λ*(7/8:ℝ)^i

variable {m n Λ j : ℕ} {r : Report} {v : ℕ → ℝ}

theorem head_bound (np : 0 < n) (Λ : ℕ) :
    nodeCap n (rounded n) Λ ≤ scale n Λ := by
  have cmp := fifth_upper (rounded_hi n np)
  unfold nodeCap perItem scale
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) n))
    (show 0 ≤ (Λ:ℝ)^26 by positivity)]

theorem shrink (half : 2*m ≤ n) : fifth m ≤ (7/8:ℝ)*fifth n := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by unfold fifth; positivity)
  rw [mul_pow,fifth_pow,fifth_pow]
  have c : 2*(m:ℝ) ≤ n := by exact_mod_cast half
  linarith only [c,Nat.cast_nonneg (α:=ℝ) m]

theorem children {q : ℕ} (half : 2*m ≤ n) (total : q*m ≤ n) (Λ : ℕ) :
    q*scale m Λ ≤ scale n Λ*(7/8:ℝ) := by
  have c : (q:ℝ)*m ≤ n := by exact_mod_cast total
  have cmp := mul_le_mul c (shrink half) (by unfold fifth; positivity) (Nat.cast_nonneg _)
  unfold scale
  linarith only [mul_le_mul_of_nonneg_right cmp (show 0 ≤ (Λ:ℝ)^26 by positivity)]

theorem geometric (j : ℕ) : ∑ i ∈ range j, ((i:ℝ)+1)*(7/8:ℝ)^i ≤ 64 := by
  have exact_sum : (∑ i ∈ range j, ((i:ℝ)+1)*(7/8:ℝ)^i) +
      (8*(j:ℝ)+64)*(7/8:ℝ)^j = 64 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [sum_range_succ,Nat.cast_succ,pow_succ]
      linarith only [ih]
  exact (le_add_of_nonneg_right (by positivity)).trans_eq exact_sum

theorem Bound.budget (h : Bound j n Λ r v) (np : 0 < n) :
    r.pay ≤ weighted j v ∧ weighted j v ≤ 128*(n:ℝ)^(6/5:ℝ)*(Λ:ℝ)^26 := by
  constructor
  · exact h.paid.trans (sum_le_sum (fun i _ =>
      le_mul_of_one_le_left (h.nn i) (by simp)))
  have eq : (n:ℝ)^(6/5:ℝ) = n*fifth n := by
    rw [show (6/5:ℝ) = 1+1/5 by norm_num,
      Real.rpow_add (Nat.cast_pos.mpr np),Real.rpow_one]
    rfl
  calc
    weighted j v ≤ ∑ i ∈ range j, scale n Λ * (((i:ℝ)+1)*(7/8:ℝ)^i) := by
      exact sum_le_sum (fun i _ => (mul_le_mul_of_nonneg_left (h.level i)
        (show 0 ≤ (i:ℝ)+1 by positivity)).trans_eq (by ring))
    _ ≤ scale n Λ * 64 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric _) (by unfold scale fifth; positivity)
    _ = _ := by rw [eq]; unfold scale; ring

/-- Active paths have a separate linear bound for storage. -/
theorem chain (m : ℕ → ℕ) (half : ∀ i, 2*m (i+1) ≤ m i) (j : ℕ) :
    ∑ i ∈ range j, m i ≤ 2*m 0 := by
  suffices (∑ i ∈ range j, m i) + 2*m j ≤ 2*m 0 by omega
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ]; have := half j; omega

theorem terminal (np : 0 < n) (fee : r.pay ≤ nodeCap n (rounded n) Λ) (j : ℕ) :
    Bound (j+1) n Λ r (prepend n Λ (fun _ => 0)) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [sum_range_succ',prepend,sum_const_zero,zero_add,add_zero] using fee
  · rintro (_|i)
    · unfold prepend nodeCap perItem
      positivity
    exact le_rfl
  rintro (_|i)
  · simpa [prepend] using head_bound np Λ
  change 0 ≤ _
  unfold scale fifth
  positivity

theorem merge {J : Type*} [Fintype J] {kids : J → Report} {work : J → ℕ → ℝ}
    (np : 0 < n) (half : 2*m ≤ n) (total : Fintype.card J*m ≤ n)
    (fee : r.pay ≤ (∑ z, (kids z).pay) + nodeCap n (rounded n) Λ)
    (ih : ∀ z, Bound j m Λ (kids z) (work z)) :
    Bound (j+1) n Λ r (prepend n Λ (fun i => ∑ z, work z i)) := by
  refine ⟨?_,?_,?_⟩
  · rw [sum_range_succ']
    simp only [prepend]
    rw [sum_comm]
    exact fee.trans (add_le_add (sum_le_sum (fun z _ => (ih z).paid)) le_rfl)
  · rintro (_|i)
    · unfold prepend nodeCap perItem
      positivity
    exact sum_nonneg (fun z _ => (ih z).nn i)
  rintro (_|i)
  · simpa [prepend] using head_bound np Λ
  apply (sum_le_sum (s:=univ) (fun z _ => (ih z).level i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (children half total Λ) (by positivity)

universe u v
abbrev Profile := (ℕ → ℝ) → Child.{u}

variable {G : Type u} {I : Type v} [DecidableEq G] [AddCommGroup G] [Fintype G]
  [DecidableEq I] [Fintype I] [Nonempty I]
  {x : I → G} {w : ℕ} {a b : I ≃ G} {sub : Profile.{u}} {child : Child.{u}}

/-- The nonrecursive cases use the original layer with no permitted
child call. The recursive case retains one separate profile per coset. -/
inductive Tree (sub : Profile.{u}) (x : I → G) (w Λ : ℕ) :
    (ℕ → ℝ) → Report → (I ≃ G) → (I ≃ G) → Prop
  | leaf {r : Report} {a b : I ≃ G}
      (run : Layer (program w Λ 0) x (rounded (Fintype.card G)) w Λ r a b) :
      Tree sub x w Λ (prepend (Fintype.card G) Λ (fun _ => 0)) r a b
  | split {L M F : ℕ} {S : Finset G} {a b : I ≃ G}
      {K : AddSubgroup G} [Fintype K] [Fintype (G ⧸ K)]
      {kids : (G ⧸ K) → Report} {p t : (G ⧸ K) → Equiv.Perm K}
      {f : Family.Returns K → Report} {work : (G ⧸ K) → ℕ → ℝ}
      (h : Setup x S (rounded (Fintype.card G)) w Λ L M F)
      (d : Family h K) (post : d.Post f)
      (calls : ∀ i, sub (work i) K (d.z i) (kids i) (p i) (t i))
      (sums : d.Answers p t) (out : d.Reply p t (f (p,t)) a b) :
      Tree sub x w Λ (prepend (Fintype.card G) Λ (fun i => ∑ z, work z i))
        ((d.total kids).add (initCap (Fintype.card G) L Λ)) a b

def nested (w Λ : ℕ) : ℕ → Profile.{u}
  | 0 => fun _ => program w Λ 0
  | j+1 => fun v _ _ _ _ z => Tree (nested w Λ j) z w Λ v

def Annotates (child : Child.{u}) (sub : Profile.{u}) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    ∀ {z : H → H} {r : Report} {p t : Equiv.Perm H}, child H z r p t → ∃ v, sub v H z r p t

theorem tree (ih : Annotates child sub)
    (run : Layer child x (rounded (Fintype.card G)) w Λ r a b) :
    ∃ v, Tree sub x w Λ v r a b := by
  cases run with
  | fourth small act => exact ⟨_,.leaf (.fourth small act)⟩
  | heavy h counts picked inside proc route =>
    exact ⟨_,.leaf (.heavy h counts picked inside proc route)⟩
  | short h stop act => exact ⟨_,.leaf (.short h stop act)⟩
  | walk h act => exact ⟨_,.leaf (.walk h act)⟩
  | subgroup h d post calls sums out =>
    choose v valid using fun i => ih _ (calls i)
    exact ⟨_,.split h d post valid sums out⟩

theorem annotate (w Λ j : ℕ) :
    Annotates (program.{u} w Λ j) (nested w Λ j) := by
  induction j with
  | zero =>
    intro H _ _ _ z r p t h
    exact False.elim h
  | succ j ih =>
    intro H _ _ _ z r p t h
    rw [program] at h
    simp only [nested]
    exact tree ih h

def Checked (sub : Profile.{u}) (j w Λ : ℕ) :=
  ∀ (H : Type u) [Fintype H] [DecidableEq H] [AddCommGroup H],
    Fintype.card H < 2^w → ∀ {z : H → H} {r : Report} {p t : Equiv.Perm H} {v : ℕ → ℝ},
      sub v H z r p t → Bound j (Fintype.card H) Λ r v

theorem Tree.bound (run : Tree sub x w Λ v r a b)
    (ih : Checked sub j w Λ) (wp : 1024 ≤ w) (big : Fintype.card G < 2^w)
    (base : w^200 ≤ Λ) : Bound (j+1) (Fintype.card G) Λ r v := by
  cases run with
  | leaf act =>
    have none : ChildBound (program.{u} w Λ 0) (Fintype.card G) 0 :=
      fun _ _ _ _ _ _ _ _ _ h => False.elim h
    apply terminal Fintype.card_pos
    simpa only [mul_zero,zero_add] using
      (act.sound none le_rfl wp big base (round_pos _ Fintype.card_pos)).2.2.1
  | @split L M F S a' b' K _ _ kids p t f work h d post calls sums out =>
    have half : 2*Fintype.card K ≤ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact half_order d.proper
    have mass : Fintype.card (G ⧸ K)*Fintype.card K = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using order_identity K
    have small : Fintype.card K < 2^w := by omega
    refine merge Fintype.card_pos half mass.le ?_ (fun z => ih K small (calls z))
    change initCap _ _ _ + ((∑ z, (kids z).pay) + returnCap _ _ _) ≤ _
    linarith only [h.size.return_bound]

theorem check (wp : 1024 ≤ w) (base : w^200 ≤ Λ) (j : ℕ) :
    Checked (nested.{u} w Λ j) j w Λ := by
  induction j with
  | zero =>
    intro H _ _ _ big z r p t v h
    exact False.elim h
  | succ j ih =>
    intro H _ _ _ big z r p t v h
    rw [nested] at h
    exact h.bound ih wp big base

/-- Stratify the very same recursive report, with the original
permutations at each child. Local budgets include the postprocessing
envelope for arbitrary correct child replies. -/
theorem root
    (run : Layer (program w Λ (w-1)) x (rounded (Fintype.card G)) w Λ r a b)
    (wp : 1024 ≤ w) (big : Fintype.card G < 2^w) (base : w^200 ≤ Λ) :
    ∃ v, Tree (nested w Λ (w-1)) x w Λ v r a b ∧
      Bound w (Fintype.card G) Λ r v ∧ r.pay ≤ weighted w v ∧
      weighted w v ≤ 128*(Fintype.card G:ℝ)^(6/5:ℝ)*(Λ:ℝ)^26 := by
  obtain ⟨v,tr⟩ := tree (annotate _ _ _) run
  have b := tr.bound (check wp base _) wp big base
  rw [show w-1+1 = w by omega] at b
  exact ⟨_,tr,b,b.budget Fintype.card_pos⟩

omit [Nonempty I] in
theorem fifth_budget (x : I → G) :
    let n := Fintype.card G
    let w := scaleLog n
    Adaptive.Sound x (Fifth x w (w^200)) (128*(n:ℝ)^(6/5:ℝ)*(w:ℝ)^5200) := by
  intro n w a b c cost done cert
  obtain ⟨ne,run⟩ := cert
  let _ : Nonempty I := ne
  obtain ⟨lim,_,_,_⟩ := any_root run (log_large _) (log_big _) le_rfl
  obtain ⟨_,_,_,low,high⟩ := root run (log_large _) (log_big _) le_rfl
  exact ⟨run.sum,lim.1,lim.2,low.trans (by
    rw [Nat.cast_pow,← pow_mul] at high
    exact high)⟩

end ModularGame.WeightedDepth
