import ModularGame.Lower.Center

/-!
# Certifying exact-size hard instances

The holes can use any subset of the available marked addresses. This
freedom removes divisibility constraints on all three input sizes.
-/
open Finset Function
noncomputable section
namespace ModularGame.Lower
open Digits

variable {P q b k t n m d : ℕ} {U : Finset (ZMod P)} {B : Board U q}

/-- A choice of marked states indexed by the missing occurrences. -/
structure Marks (U : Finset (ZMod P)) (t k m : ℕ) where
  ρ : ZMod k →+* ZMod t
  x : Fin m → U
  z : Fin m → ZMod k
  start : ∀ i, ρ (z i) = 0
  distinct : Injective (fun i => ((x i).val,z i))

def Marks.v (A : Marks U t k m) (i : Fin m) : Bank P k := (((A.x i).val,0),A.z i)

theorem Marks.inj (A : Marks U t k m) : Injective A.v := by
  intro i j e
  exact A.distinct (congrArg (fun w : Bank P k => (w.1.1,w.2)) e)

theorem marks_exists [NeZero t] [NeZero b] (space : m ≤ U.card*b) :
    Nonempty (Marks U t (b*t) m) := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ U × Fin b) :=
    Embedding.nonempty_of_card_le (by simpa using space)
  let a (j : Fin b) := ((j.val*t:ℕ) : ZMod (b*t))
  have ij (j : Fin b) : (a j).val = j.val*t :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right j.isLt (NeZero.pos _))
  let ρ := ZMod.castHom (show t ∣ b*t from dvd_mul_left _ _) (ZMod t)
  refine ⟨ρ,fun i => (e i).1,fun i => a (e i).2,?_,?_⟩
  · intro i
    simp [a,ρ,ZMod.cast_natCast (show t ∣ b*t from dvd_mul_left _ _)]
  · intro i j h
    obtain ⟨f,g⟩ := Prod.mk.inj h
    have d := congrArg ZMod.val g
    rw [ij,ij] at d
    exact e.injective (Prod.ext (Subtype.ext f) (Fin.ext (Nat.eq_of_mul_eq_mul_right (NeZero.pos t) d)))

variable {G F : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup F] [Fintype F] [DecidableEq F]

/-- Criterion shared by the sparse and the packed embeddings. -/
theorem marked_instance [NeZero P] [NeZero q] (C : Clock B k) (s : UniqueSums U) (hm : 1 < m)
    (A : Marks U t k m) (e : G ≃+ F) (T : Equiv.Perm G)
    (E : St → Bank P k → G) (inj : Injective (E 0)) (r : Fin m → G)
    (support : (univ.image r).card = d)
    (sum : ∑ i, (T.symm (E 0 (A.v i)) - E 0 (A.v i)) = ∑ i, r i)
    (pairs : ∀ i j l, Realizes (· ∈ Set.range (E 0 ∘ A.v))
      (fun p => T (r l + E 0 (A.v i) + E 0 (A.v j) - p)) E (program C) ((A.x i).val + (A.x j).val)) :
    Hard F m d (28*((q+2)*t) - 1) := by
  have two : 1 < Fintype.card (Fin m) := by simpa using hm
  have base (w : Bank P k) (h : E 0 w ∈ Set.range (E 0 ∘ A.v)) : Marked U A.ρ w := by
    obtain ⟨i,hi⟩ := h
    rw [← inj hi]
    exact ⟨⟨A.x i,rfl⟩,A.start i⟩
  have inst := hard_transport e T (inj.comp A.inj) r two sum
    (L:=28*((q+2)*t)) (fun i j l _ =>
      (pairs i j l).delay A.ρ base s (A.x i) (active_pair (A.x i).property (A.x j).property)
        (A.z i) (A.start i))
  rwa [Fintype.card_fin,support] at inst


/-- The long-path construction in Z/nZ for a chosen set of marks. -/
theorem hard_exact_marks [NeZero P] [NeZero k] [NeZero q] [NeZero n]
    (C : Clock B k) (s : UniqueSums U) (A : Marks U t k m)
    (room : Room n P k) (hm : 1 < m) (pd : 0 < d) (dm : d ≤ m) (dk : d ≤ k) :
    Hard (ZMod n) m d (28*((q+2)*t) - 1) := by
  obtain ⟨c,co,u,hu,only⟩ := balanced_kinds m hm
  let L : Layout P k := ⟨program C,extend A.v c (fun _ => 1),bal d m,
    (bal_le d m).trans (by exact_mod_cast dk),program_zero C,program_last C⟩
  have when (i : Fin m) : L.kind (A.v i) = c i := A.inj.extend_apply c (fun _ => 1) i
  have summ : ∑ i, L.extra (c i) = bal d m := by
    rw [sum_eq_single u]
    · simp [Layout.extra,hu,L]
    · intro i _ ne
      exact ite_eq_right (fun h => ne (only i h))
    · simp
  obtain ⟨T,ok⟩ := L.install room
  have inj : Injective (L.state n 0) := fun _ _ h => (L.state_inj room h).2
  refine marked_instance C s hm A (AddEquiv.refl _) T (L.state n) inj
    (fun i => pending n P k d i.val) (support room dm pd dk) ?_ ?_
  · have eq (i : Fin m) :
        T.symm (L.state n 0 (A.v i)) - L.state n 0 (A.v i) =
        addr n P k (offset (c i)) 0 (L.extra (c i)) := by
      rw [← when]
      exact L.missing ok _ _
    simp only [eq,pending]
    rw [sum_addr n P k (fun i => offset (c i)) (fun i => L.extra (c i)),
      sum_addr n P k (fun _ : Fin m => 0) (fun i => label d i.val),co,summ,label_sum,sum_const_zero]
  · intro i j l
    let h : ℤ := ((A.x i).val.val : ℤ) + (A.x j).val.val
    let Q : ℤ := label d l.val + (A.z i).val + (A.z j).val
    have hb : 0 ≤ h ∧ h ≤ 2*(P:ℤ) := by
      have := (A.x i).val.val_lt
      have := (A.x j).val.val_lt
      unfold h
      omega
    have qb : -(k:ℤ) ≤ Q ∧ Q ≤ 3*(k:ℤ) := by
      have := (A.z i).val_lt
      have := (A.z j).val_lt
      have := abs_le.mp (label_le d l.val)
      unfold Q
      omega
    have ae : pending n P k d l.val + L.state n 0 (A.v i) + L.state n 0 (A.v j) =
        addr n P k 0 h Q := by
      simp only [pending,Marks.v,L.state_zero,addr_add,zero_add,h,Q]
    have ce : (h : ZMod P) = (A.x i).val + (A.x j).val := by simp [h]
    rw [ae,← ce]
    exact L.realizes room ok hb qb (fun _ ⟨i,hi⟩ => ⟨A.v i,hi.symm⟩)

theorem hard_exact [NeZero P] [NeZero b] [NeZero t] [NeZero q] [NeZero n]
    (s : UniqueSums U) (enough : U.card ≤ q) (size : U.card * 3 + 2*q ≤ P*5)
    (space : m ≤ U.card*b) (room : Room n P (b*t)) (hm : 1 < m)
    (pd : 0 < d) (dm : d ≤ m) (dk : d ≤ b*t) :
    Hard (ZMod n) m d (28*((q+2)*t) - 1) := by
  obtain ⟨D⟩ := board_exists enough size
  obtain ⟨C⟩ := clock_exists (k:=b*t) D
  obtain ⟨A⟩ := marks_exists (t:=t) space
  exact hard_exact_marks C s A room hm pd dm dk

end ModularGame.Lower
