import ModularGame.RetireLimit
import ModularGame.WalkSpectrum

/-!
# Collecting pending occurrences from a fixed reference population

For distinct-value sampling choose one representative occurrence
per value before the stage. Accept a trade precisely when it
releases an assigned representative. The same analysis works for
any reference set, including all light occurrences.
-/
open Finset
noncomputable section
namespace ModularGame.Support
open Matching Mixing Trade

variable {G I : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
  [DecidableEq I] [Fintype I] {M N : Matching I G} {x : I → G} {Z X : Finset I}
  {m d : ℕ} {j : I} {f : G → G → G} {i : G × G → I} {P : G × G → Matching I G}

structure Held (x : I → G) (Z : Finset I) (m : ℕ) (M : Matching I G) (X : Finset I) : Prop where
  ok : M.Valid x
  holes : M.holes.card = m
  inside : X ⊆ Z
  apart : Disjoint M.used X

def eligible (Z : Finset I) (M : Matching I G) := Z ∩ M.used

def choices (x : I → G) (Z : Finset I) (M : Matching I G) (j : I) (f : G → G → G) :=
  accepted M x j (eligible Z M) f

structure Pickup (x : I → G) (Z : Finset I) (M : Matching I G) (X : Finset I)
    (j : I) (f : G → G → G) (i : G × G → I) (P : G × G → Matching I G) : Prop where
  fresh : j ∉ M.used
  waiting : j ∉ X
  pair : ∀ h, M.Pairing x h (f h)
  placed : ∀ p ∈ choices x Z M j f, i p ∈ eligible Z M ∧ source M x (i p) j = f p.1 p.2 ∧
    ∃ c, Exchange M (P p) x (i p) j p.1 c ∧ (P p).Valid x ∧
      (P p).used = insert j (M.used.erase (i p)) ∧ c ≤ charge M x p

theorem Held.count (a : Held x Z m M X) (size : Fintype.card I = Fintype.card G) :
    (Z \ eligible Z M).card ≤ m := by
  have sub : Z \ eligible Z M ⊆ M.usedᶜ := by
    intro i hi
    obtain ⟨inside,out⟩ := mem_sdiff.mp hi
    exact mem_compl.mpr (fun mem => out (mem_inter.mpr ⟨inside,mem⟩))
  apply (card_le_card sub).trans
  rw [card_compl,size,← a.holes,a.ok.card_holes]

theorem Held.many (a : Held x Z m M X) (size : Fintype.card I = Fintype.card G)
    (small : 16*m ≤ Z.card) (mp : 0 < m) :
    0 < (eligible Z M).card ∧ Z.card ≤ 2*(eligible Z M).card := by
  have := a.count size
  have := card_sdiff_add_card_eq_card (show eligible Z M ⊆ Z from inter_subset_left)
  omega

theorem Held.pickup (a : Held x Z m M X) (size : Fintype.card I = Fintype.card G)
    (room : X.card < m) :
    ∃ j f i P, Pickup x Z M X j f i P := by
  have cap : X.card < M.usedᶜ.card := by
    rw [card_compl,size,←a.ok.card_holes,a.holes]
    exact room
  obtain ⟨j,hj,out⟩ := not_subset.mp (show ¬ M.usedᶜ ⊆ X from fun h =>
    cap.not_ge (card_le_card h))
  have fresh := mem_compl.mp hj
  choose f pair using fun h => pairing_exists a.ok h
  have each (p : G × G) : ∃ i N, p ∈ choices x Z M j f →
      i ∈ eligible Z M ∧ source M x i j = f p.1 p.2 ∧
      ∃ c, Exchange M N x i j p.1 c ∧ N.Valid x ∧
        N.used = insert j (M.used.erase i) ∧ c ≤ charge M x p := by
    by_cases mem : p ∈ choices x Z M j f
    · obtain ⟨h,hit⟩ := mem_filter.mp mem
      obtain ⟨i,hi,eq⟩ := mem_image.mp hit
      have hs := (mem_product.mp h).2
      obtain ⟨_,trace⟩ := pair p.1 p.2 hs
      have start : source M x i j ∈ M.starts x p.1 := by rw [eq]; exact mem_starts.mpr trace.stop
      have old : M.Reaches x p.1 p.2 (source M x i j) := by
        rw [eq]
        exact (pair p.1).reach hs
      obtain ⟨N,c,trade,ok,used,le⟩ := exchange a.ok (mem_inter.mp hi).2 fresh
        (mem_holes.mp hs) start old
      exact ⟨i,N,fun _ => ⟨hi,eq,c,trade,ok,used,le⟩⟩
    exact ⟨j,M,fun h => False.elim (mem h)⟩
  choose i P good using each
  exact ⟨j,f,i,P,fresh,out,pair,good⟩

variable {p : G × G}

omit [Fintype I] in
theorem Pickup.child (b : Pickup x Z M X j f i P) (a : Held x Z m M X)
    (hp : p ∈ choices x Z M j f) :
    Held x Z m (P p) (insert (i p) X) ∧ (insert (i p) X).card = X.card+1 := by
  obtain ⟨old,_,_,_,ok,used,_⟩ := b.placed p hp
  obtain ⟨reference,assigned⟩ := mem_inter.mp old
  have dis : i p ∉ X := disjoint_left.mp a.apart assigned
  refine ⟨⟨ok,?_,insert_subset reference a.inside,?_⟩,card_insert_of_notMem dis⟩
  · have ne : j ∉ M.used.erase (i p) := fun h => b.fresh (mem_erase.mp h).2
    rw [ok.card_holes,used,card_insert_of_notMem ne,card_erase_add_one assigned,
      ← a.ok.card_holes,a.holes]
  rw [used]
  apply disjoint_left.mpr
  intro t ht hv
  rcases mem_insert.mp ht with eq|h
  · subst t
    rcases mem_insert.mp hv with eq|mem
    · exact b.fresh (eq.symm ▸ assigned)
    exact b.waiting mem
  obtain ⟨ne,mem⟩ := mem_erase.mp h
  exact disjoint_left.mp a.apart mem ((mem_insert.mp hv).resolve_left ne)

omit [Fintype I] in
theorem Pickup.fiber (b : Pickup x Z M X j f i P) (ok : M.Valid x) {u : I}
    (hu : u ∈ eligible Z M) :
    ((choices x Z M j f).filter (fun p => i p = u)).card = M.holes.card := by
  have eq (p : G × G) (hp : p ∈ choices x Z M j f) :
      i p = u ↔ f p.1 p.2 = source M x u j := by
    obtain ⟨hi,hit,_⟩ := b.placed p hp
    rw [← hit]
    exact ⟨fun h => congrArg (fun t => source M x t j) h,
      fun h => ok.right (mem_inter.mp hi).2 (mem_inter.mp hu).2 (sub_left_inj.mp h)⟩
  rw [filter_congr eq]
  exact Trade.each ok b.pair hu j

omit [Fintype I] in
theorem Pickup.uniform (b : Pickup x Z M X j f i P) (ok : M.Valid x) (Y : I → ℝ) :
    ∑ p ∈ choices x Z M j f, Y (i p) = M.holes.card * ∑ u ∈ eligible Z M, Y u := by
  rw [← sum_fiberwise_of_maps_to (g:=i) (fun p hp => (b.placed p hp).1),mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [sum_congr rfl (g:=fun _ => Y u) (fun p hp => congrArg Y (mem_filter.mp hp).2),
    sum_const,nsmul_eq_mul,b.fiber ok hu]

end ModularGame.Support
