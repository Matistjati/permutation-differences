import ModularGame.DirectLoads

/-!
# Executing the direct batch on unused occurrences

No old label is removed. Distinct resource labels are assigned to
distinct reserve indices. All the selected insertions share the
reflection parameter certified by the packing lemma.
-/
open Finset
noncomputable section
namespace ModularGame.Direct
open ModularGame.Append Endpoints Matching Flow.Split

variable {G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {D : Finset G} {r K A b : ℕ} {M : Matching I G} {x : I → G} {S : Finset I}

def Supplied (x : I → G) (D : Finset G) (S : Finset I) := ∀ d ∈ D, ∃ i ∈ S, x i = d

def Grew (M N : Matching I G) (x : I → G) (D : Finset G) (S : Finset I) (j : ℕ) :=
  Progress M N x D S j j ∧ M.used ⊆ N.used ∧
  Set.InjOn x (↑(N.used \ M.used) : Set I) ∧ ∃ c ≤ M.used.card, Exec x M N c

theorem execute (ok : M.Valid x) (dis : Disjoint M.used S) (room : Supplied x D S)
    {h : G} {V W : Finset (Pairs M.holes D)}
    (family : Selected M.holes finish start (repeats label) h W)
    (inj : Set.InjOn label (↑W : Set (Pairs M.holes D))) (sub : V ⊆ W) :
    ∃ N, Grew M N x D S V.card := by
  choose i reserved eq using (fun p : Pairs M.holes D => room p.2.val p.2.property)
  have old (p : Pairs M.holes D) : x (i p) = label p := eq p
  have pick : Set.InjOn i (↑V : Set (Pairs M.holes D)) := by
    intro p hp q hq same
    exact inj (sub hp) (sub hq) ((old p).symm.trans ((congrArg x same).trans (old q)))
  let action (p : Pairs M.holes D) : Triple I G := (i p,start p,h-finish p)
  let B := V.image action
  have pack : Packed B := by
    intro a ha b hb ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    have d : p ≠ q := fun e => ne (congrArg action e)
    exact ⟨fun e => d (pick hp hq e),fun e => d (family.distinct (sub hp) (sub hq) e),
      family.apart p (sub hp) q (sub hq),(family.apart q (sub hq) p (sub hp)).symm,
      fun e => d (family.other (sub hp) (sub hq) e)⟩
  have ready (a : Triple I G) (ha : a ∈ B) : M.Ready x h a := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    refine ⟨fun e => disjoint_left.mp dis e (reserved p),
      mem_holes.mp (family.starts p (sub hp)),mem_holes.mp (family.partners p (sub hp)),
      family.apart p (sub hp) p (sub hp),?_⟩
    change h = x (i p) + start p + (h-(start p + label p))
    rw [old]
    abel
  have run := batch_exec (h:=h) ok B.toList B.nodup_toList
    (by simpa using pack) (by simpa using ready)
  rw [toList_toFinset] at run
  obtain ⟨exec,slots,_⟩ := run
  have idx : indices B = V.image i := by
    unfold B indices
    rw [image_image]
    rfl
  rw [idx] at slots
  have avoid : Disjoint M.used (V.image i) := by
    apply dis.mono_right
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact reserved p
  have fresh : (M.used ∪ V.image i) \ M.used = V.image i := by
    ext a
    simp only [mem_sdiff,mem_union]
    have no : a ∈ M.used → a ∈ V.image i → False := fun hu => disjoint_left.mp avoid hu
    tauto
  refine ⟨_,⟨exec.valid ok,?_,?_,?_⟩,?_,?_,_,batchWork_le ok pack ready,exec⟩
  · rw [slots,card_union_of_disjoint avoid,card_image_iff.mpr pick]
  · rw [slots,fresh]
    intro a ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact ⟨reserved p,old p ▸ p.2.property⟩
  · rw [slots,fresh]
    exact card_image_le
  · rw [slots]
    exact subset_union_left
  · rw [slots,fresh]
    intro a ha b hb same
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    rw [old,old] at same
    exact congrArg i (inj (sub hp) (sub hq) same)

def denominator (n K r : ℕ) := 1536 * n * K * (1+4*r)

def Advance (M : Matching I G) (x : I → G) (D : Finset G) (S : Finset I)
    (K r b : ℕ) :=
  ∃ (N : Matching I G) (j : ℕ), Grew M N x D S j ∧ j ≤ b ∧
    min (M.holes.card * (M.holes.card * D.card)) (denominator (Fintype.card G) K r * b)
      ≤ denominator (Fintype.card G) K r * j

theorem progress (ok : M.Valid x) (two : 2 ≤ M.holes.card) (dp : 0 < D.card)
    (dis : Disjoint M.used S) (room : Supplied x D S) (small : Low M.holes D K)
    (flat : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖spectrum M.holes χ‖^2 ≤ A)
    (rp : 0 < r)
    (rate : Enough (Fintype.card G) M.holes.card (max D.card M.holes.card) A r) (b : ℕ) :
    Advance M x D S K r b := by
  obtain ⟨h,W,sel,inj,sz⟩ := choose_pairs two dp small flat rp rate
  obtain ⟨V,sub,card⟩ := exists_subset_card_eq (min_le_right b W.card)
  obtain ⟨N,grew⟩ := execute ok dis room sel inj sub
  refine ⟨N,V.card,grew,card.le.trans (min_le_left _ _),?_⟩
  rw [card]
  rcases le_total b W.card with early | late
  · rw [min_eq_left early]
    exact min_le_right _ _
  · rw [min_eq_right late]
    exact (min_le_left _ _).trans sz

end ModularGame.Direct
