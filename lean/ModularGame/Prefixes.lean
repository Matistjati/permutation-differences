import ModularGame.Random

/-!
# Greedy packing on a uniformly random prefix

Conflicts are represented by pairs of distinct vertices. The bound
counts ordered edges. Prefixes are uniform fixed-size subsets. The
guarantee on a good prefix holds in every order of its vertices.
-/
open Finset
noncomputable section
namespace ModularGame.Endpoints
variable {G : Type*} [DecidableEq G] {C : Finset (G×G)}
  {A P S : Finset G} {z : ℕ}

def edges (C : Finset (G×G)) (A : Finset G) := C ∩ A.offDiag

theorem edge_sum (C : Finset (G×G)) (sub : P ⊆ A) :
    (edges C P).card = ∑ e ∈ edges C A, if e ∈ P.offDiag then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  have e : edges C P = (edges C A).filter (fun e => e ∈ P.offDiag) := by
    ext v
    simp only [edges,mem_inter,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,offDiag_mono sub h.2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [e]

theorem prefix_count (C : Finset (G×G)) (A : Finset G) (two : 2 ≤ z) :
    ∑ P ∈ A.powersetCard z, (edges C P).card =
      (edges C A).card * (A.card-2).choose (z-2) := by
  have one (e : G × G) (he : e ∈ edges C A) :
      ∑ P ∈ A.powersetCard z, (if e ∈ P.offDiag then 1 else 0 : ℕ) =
        (A.card-2).choose (z-2) := by
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp (mem_inter.mp he).2
    have eq (P : Finset G) : e ∈ P.offDiag ↔ ({e.1,e.2} : Finset G) ⊆ P := by
      simp [mem_offDiag,ne,insert_subset_iff]
    have sub : ({e.1,e.2} : Finset G) ⊆ A := (eq A).mp (mem_inter.mp he).2
    simp only [eq,sum_boole,Nat.cast_id]
    rw [card_filter_powersetCard_subset _ _ _ sub (by rwa [card_pair ne]),card_pair ne]
  rw [sum_congr rfl (fun P hP => edge_sum C (mem_powersetCard.mp hP).1),sum_comm,
    sum_congr rfl one,sum_const,smul_eq_mul]

omit [DecidableEq G] in
theorem pairs_card (A : Finset G) : A.offDiag.card = A.card * (A.card-1) := by
  rw [offDiag_card,Nat.mul_sub,mul_one]

theorem prefix_double_count (A : Finset G) (two : 2 ≤ z) :
    A.card * (A.card-1) * (A.card-2).choose (z-2) =
      (A.powersetCard z).card * (z*(z-1)) := by
  have all (P : Finset G) (hp : P ∈ A.powersetCard z) :
      (edges A.offDiag P).card = z*(z-1) := by
    rw [edges,inter_eq_right.mpr (offDiag_mono (mem_powersetCard.mp hp).1),pairs_card,
      (mem_powersetCard.mp hp).2]
  have count := prefix_count A.offDiag A two
  rw [sum_congr rfl all,sum_const,smul_eq_mul,edges,inter_self,pairs_card] at count
  exact count.symm

def width (n c : ℕ) := max 1 (n*n / (16*(n+c)))

theorem width_pos (n c : ℕ) : 0 < width n c := Nat.le_max_left _ _

theorem width_le {n : ℕ} (pos : 0 < n) (c : ℕ) : width n c ≤ n := by
  apply max_le pos
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))

theorem width_lower {n : ℕ} (pos : 0 < n) (c : ℕ) :
    n*n ≤ 32*(n+c)*width n c := by
  have up : n*n < n*n/(16*(n+c))*(16*(n+c)) + 16*(n+c) := Nat.lt_div_mul_add (by omega)
  have w : n*n/(16*(n+c)) + 1 ≤ 2*width n c := by unfold width; omega
  have lo := Nat.mul_le_mul_right (16*(n+c)) w
  linarith

theorem width_rate {n : ℕ} {c : ℕ} (two : 2 ≤ width n c) (pos : 0 < n) :
    8*c*(width n c - 1) ≤ n*(n-1) := by
  have size := width_le pos c
  have eq : width n c = n*n/(16*(n+c)) := by unfold width at *; omega
  have up : width n c * (16*(n+c)) ≤ n*n := by rw [eq]; exact Nat.div_mul_le_self _ _
  have half : n*n ≤ 2*(n*(n-1)) := by
    rw [Nat.mul_sub,mul_one]
    have sq := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
    omega
  have low := Nat.mul_le_mul_right (width n c) (show 16*c ≤ 16*(n+c) by omega)
  have small := Nat.mul_le_mul_left (8*c) (Nat.sub_le (width n c) 1)
  linarith

def takeSize (A : Finset G) (C : Finset (G×G)) := width A.card (edges C A).card

/-- At most one eighth as many ordered conflicts as sampled vertices
in expectation, without assuming independent inclusion. -/
theorem prefix_expect (A : Finset G) (C : Finset (G×G)) (pos : 0 < A.card) :
    let z := takeSize A C
    8 * (∑ P ∈ A.powersetCard z, (edges C P).card) ≤
      (A.powersetCard z).card * z := by
  intro z
  by_cases two : 2 ≤ z
  · have zn : z ≤ A.card := width_le pos _
    have rate : 8*(edges C A).card*(z-1) ≤ A.card*(A.card-1) := width_rate two pos
    have p : 0 < A.card*(A.card-1) := Nat.mul_pos pos (by omega)
    rw [prefix_count C A two]
    apply Nat.le_of_mul_le_mul_left _ p
    have h := Nat.mul_le_mul_right ((A.powersetCard z).card*z) rate
    calc
      _ = 8 * (edges C A).card *
          (A.card*(A.card-1)*(A.card-2).choose (z-2)) := by ring
      _ = 8*(edges C A).card*(z-1)*((A.powersetCard z).card*z) := by
        rw [prefix_double_count A two]; ring
      _ ≤ _ := h
  · have low (P : Finset G) (hp : P ∈ A.powersetCard z) : (edges C P).card = 0 := by
      have e : P.offDiag.card = 0 := by
        rw [pairs_card,(mem_powersetCard.mp hp).2,Nat.sub_eq_zero_of_le (by omega),mul_zero]
      exact Nat.eq_zero_of_le_zero ((card_le_card inter_subset_right).trans e.le)
    rw [sum_eq_zero low,mul_zero]
    exact Nat.zero_le _

def goodPrefixes (A : Finset G) (C : Finset (G×G)) :=
  (A.powersetCard (takeSize A C)).filter (fun P => 2 * (edges C P).card ≤ takeSize A C)

/-- At least three quarters of prefixes have few conflicts. -/
theorem prefix_probability (A : Finset G) (C : Finset (G×G)) (pos : 0 < A.card) :
    3 * (A.powersetCard (takeSize A C)).card ≤ 4 * (goodPrefixes A C).card := by
  let z := takeSize A C
  have zp : 0 < z := width_pos _ _
  let all := A.powersetCard z
  let bad := all.filter (fun P => ¬ 2 * (edges C P).card ≤ z)
  have size : (goodPrefixes A C).card + bad.card = all.card :=
    card_filter_add_card_filter_not _
  have low : bad.card * z ≤ 2 * (∑ P ∈ all, (edges C P).card) := by
    calc
      _ = ∑ _ ∈ bad, z := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ P ∈ bad, 2 * (edges C P).card := sum_le_sum fun P hP =>
        (Nat.lt_of_not_ge (mem_filter.mp hP).2).le
      _ ≤ ∑ P ∈ all, 2 * (edges C P).card := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [mul_sum]
  have up : 8 * (∑ P ∈ all, (edges C P).card) ≤ all.card * z := prefix_expect A C pos
  have e : 4 * bad.card ≤ all.card := Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; omega) zp
  change 3 * all.card ≤ _
  omega

/-- Each vertex is taken if and only if it cannot be blocked by a
previously chosen vertex. The scan order is arbitrary. -/
inductive Scan (C : Finset (G×G)) : Finset G → Finset G → Prop
  | start : Scan C ∅ ∅
  | skip {A S : Finset G} {a : G} (prev : Scan C A S) (fresh : a ∉ A)
      (blocked : ∃ b ∈ S, (a,b) ∈ C) : Scan C (insert a A) S
  | take {A S : Finset G} {a : G} (prev : Scan C A S) (fresh : a ∉ A)
      (clear : ∀ b ∈ S, (a,b) ∉ C) : Scan C (insert a A) (insert a S)

def Mirror (C : Finset (G×G)) := ∀ a b, (a,b) ∈ C → (b,a) ∈ C

theorem Scan.sub (run : Scan C A S) : S ⊆ A := by
  induction run with
  | start => exact Subset.rfl
  | skip _ _ _ ih => exact ih.trans (subset_insert _ _)
  | take _ _ _ ih => exact insert_subset_insert _ ih

theorem Scan.clean (run : Scan C A S) (mirror : Mirror C) :
    (↑S : Set G).Pairwise (fun a b => (a,b) ∉ C) := by
  induction run with
  | start => simp
  | skip _ _ _ ih => exact ih
  | @take A S a _ _ clear ih =>
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl | hiS <;> rcases mem_insert.mp hj with rfl | hjS
    · exact (ne rfl).elim
    · exact clear _ hjS
    · exact fun h => clear _ hiS (mirror _ _ h)
    · exact ih hiS hjS ne

theorem Scan.blocked (run : Scan C A S) : ∀ a ∈ A, a ∉ S → ∃ b ∈ S, (a,b) ∈ C := by
  induction run with
  | start => simp
  | skip _ _ hit ih =>
    intro a ha no
    rcases mem_insert.mp ha with rfl | ha
    · exact hit
    · exact ih a ha no
  | take _ _ _ ih =>
    intro a ha no
    rcases mem_insert.mp ha with rfl | ha
    · exact (no (mem_insert_self _ _)).elim
    obtain ⟨b,hb,hit⟩ := ih a ha (fun h => no (mem_insert_of_mem h))
    exact ⟨b,mem_insert_of_mem hb,hit⟩

theorem Scan.count (run : Scan C A S) : A.card ≤ S.card + (edges C A).card := by
  have sub : A \ S ⊆ (edges C A).image Prod.fst := by
    intro a ha
    obtain ⟨h,no⟩ := mem_sdiff.mp ha
    obtain ⟨b,hb,hit⟩ := run.blocked a h no
    have ne : a ≠ b := fun e => no (e.symm ▸ hb)
    exact mem_image.mpr ⟨(a,b),mem_inter.mpr ⟨hit,mem_offDiag.mpr ⟨h,run.sub hb,ne⟩⟩,rfl⟩
  have lo : (A \ S).card ≤ (edges C A).card := (card_le_card sub).trans card_image_le
  have e := card_le_card_sdiff_add_card (s:=A) (t:=S)
  omega

theorem Scan.more (run : Scan C P S) (A : Finset G) :
    ∃ T, S ⊆ T ∧ Scan C (A ∪ P) T := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,by simpa using run⟩
  | @insert a A _ ih =>
    obtain ⟨T,sub,scan⟩ := ih
    rw [insert_union]
    by_cases inP : a ∈ A ∪ P
    · rw [insert_eq_of_mem inP]
      exact ⟨T,sub,scan⟩
    by_cases hit : ∃ b ∈ T, (a,b) ∈ C
    · exact ⟨T,sub,.skip scan inP hit⟩
    · exact ⟨insert a T,sub.trans (subset_insert _ _),.take scan inP
        (by push Not at hit; exact hit)⟩

theorem scan_exists (C : Finset (G×G)) (A : Finset G) : ∃ S, Scan C A S := by
  obtain ⟨S,_,run⟩ := (Scan.start (C:=C)).more A
  exact ⟨S,by simpa using run⟩

theorem good_scan (good : P ∈ goodPrefixes A C) (run : Scan C P S) :
    takeSize A C ≤ 2*S.card := by
  obtain ⟨sub,lo⟩ := mem_filter.mp good
  have eq := (mem_powersetCard.mp sub).2
  have h := run.count
  omega

end ModularGame.Endpoints
