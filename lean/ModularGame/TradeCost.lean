import ModularGame.Trade

/-!
# Exact sampling identities for an exchange

The samples are a reflection and a hole. Replacing the hole by the
paired start is a bijection for each reflection. Every eligible
occurrence has exactly m accepting samples. The path charge adds
one unit per sample, including rejections.
-/
open Finset
noncomputable section
namespace ModularGame.Trade
open Matching Mixing

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {M : Matching I G} {x : I → G} {i j : I} {A : Finset I}
  {f : G → G → G} {p : G × G}

def startsFor (M : Matching I G) (x : I → G) (j : I) (A : Finset I) :=
  A.image (fun i => source M x i j)

def accepted (M : Matching I G) (x : I → G) (j : I) (A : Finset I)
    (f : G → G → G) := (events M).filter (fun p => f p.1 p.2 ∈ startsFor M x j A)

def charge (M : Matching I G) (x : I → G) (p : G × G) := (M.path x p.1 p.2).card

theorem uniform (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h)) (D : Finset G) :
    ((events M).filter (fun p => f p.1 p.2 ∈ D)).card = M.holes.card * D.card := by
  have eq := marginal ok pair (fun v => if v ∈ D then (1:ℝ) else 0)
  rw [sum_boole,sum_boole,filter_mem_eq_inter,univ_inter] at eq
  exact_mod_cast eq

theorem count (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (j : I) :
    (accepted M x j A f).card = M.holes.card * A.card := by
  have inj : Set.InjOn (fun i => source M x i j) (↑A : Set I) :=
    fun _ ha _ hb eq => ok.right (sub ha) (sub hb) (sub_left_inj.mp eq)
  unfold accepted
  rw [uniform ok pair,startsFor,card_image_iff.mpr inj]

theorem each (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (hi : i ∈ A) (j : I) :
    ((accepted M x j A f).filter (fun p => f p.1 p.2 = source M x i j)).card =
      M.holes.card := by
  have eq : (accepted M x j A f).filter (fun p => f p.1 p.2 = source M x i j) =
      (events M).filter (fun p => f p.1 p.2 ∈ ({source M x i j} : Finset G)) := by
    ext p
    have mem : source M x i j ∈ startsFor M x j A := mem_image_of_mem _ hi
    simp only [accepted,mem_filter,mem_singleton]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ mem⟩,h.2⟩⟩
  rw [eq,uniform ok pair,card_singleton,mul_one]

theorem total (ok : M.Valid x) (j : I) (A : Finset I) (f : G → G → G) :
    (events M).card + ∑ p ∈ accepted M x j A f, charge M x p ≤ (Fintype.card G)^2 := by
  have full : ∑ p ∈ events M, charge M x p ≤ Fintype.card G * M.used.card := by
    rw [events,sum_product]
    apply le_trans (b:=∑ _h : G, M.used.card)
    · exact sum_le_sum fun h _ => sum_path_le ok h M.holes id
        (fun _ hs => mem_holes.mp hs) (Set.injOn_id _)
    · rw [sum_const,card_univ,smul_eq_mul]
  have sub : accepted M x j A f ⊆ events M := filter_subset _ _
  apply (Nat.add_le_add_left ((sum_le_sum_of_subset sub).trans full) _).trans
  rw [event_card,← Nat.mul_add,ok.card_holes,Nat.sub_add_cancel ok.card_used_le,sq]

theorem mean_cost (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (j : I) :
    ((events M).card + ∑ p ∈ accepted M x j A f, (charge M x p:ℝ)) /
        (accepted M x j A f).card ≤
      (Fintype.card G:ℝ)^2 / (M.holes.card * (A.card:ℝ)) := by
  rw [count ok pair sub,Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast total ok j A f

variable [DecidableEq I]

theorem accept (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (hj : j ∉ M.used) (hp : p ∈ accepted M x j A f) :
    ∃ i ∈ A, ∃ N c, Exchange M N x i j p.1 c ∧ N.Valid x ∧
      N.used = insert j (M.used.erase i) ∧ c ≤ charge M x p := by
  obtain ⟨mem,hit⟩ := mem_filter.mp hp
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  have hs := (mem_product.mp mem).2
  obtain ⟨_,trace⟩ := pair p.1 p.2 hs
  have start : source M x i j ∈ M.starts x p.1 := by rw [eq]; exact mem_starts.mpr trace.stop
  have old : M.Reaches x p.1 p.2 (source M x i j) := by rw [eq]; exact (pair p.1).reach hs
  exact ⟨i,hi,exchange ok (sub hi) hj (mem_holes.mp hs) start old⟩

theorem cheap (ok : M.Valid x) (sub : A ⊆ M.used) (hj : j ∉ M.used)
    (pos : 0 < M.holes.card) (many : 0 < A.card) :
    ∃ i ∈ A, ∃ N h c, Exchange M N x i j h c ∧ N.Valid x ∧
      N.used = insert j (M.used.erase i) ∧
      Fintype.card G * M.holes.card + c * (M.holes.card * A.card) ≤ (Fintype.card G)^2 := by
  choose f pair using fun h => pairing_exists ok h
  have cnt := count ok pair sub j
  have nonempty : (accepted M x j A f).Nonempty :=
    card_pos.mp (by rw [cnt]; exact Nat.mul_pos pos many)
  obtain ⟨p,hp,minimal⟩ := exists_min_image _ (charge M x) nonempty
  obtain ⟨i,hi,N,c,change,valid,used,le⟩ := accept ok pair sub hj hp
  refine ⟨i,hi,N,p.1,c,change,valid,used,?_⟩
  have work := sum_le_sum (s:=accepted M x j A f) (f:=fun _ => c)
    (g:=charge M x) (fun a ha => le.trans (minimal _ ha))
  rw [sum_const,smul_eq_mul,cnt,mul_comm _ c] at work
  rw [← event_card]
  exact (Nat.add_le_add_left work _).trans (total ok j A f)

end ModularGame.Trade
