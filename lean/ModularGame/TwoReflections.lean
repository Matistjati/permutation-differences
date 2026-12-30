import ModularGame.VirtualRestore

/-!
# Two reflections

After the first reorientation and restoration, either at least half
of the last vertices are already holes, or at least half are initial
vertices. In the latter case open precisely those initial vertices.
One ordinary insertion batch at the second reflection suffices.
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype G]
  {M N P : Matching I G} {x y : I → G} {h k : G} {c : ℕ}
  {B D : Finset (Triple I G)} {start : Triple I G → G} {trail : Triple I G → List I}
  {C : G → Prop}

theorem open_half (ok : M.Valid y) (closed : M.Closed y h C)
    (avoid : ∀ v ∈ ends B, ¬ C v) (slots : ∀ v ∈ ends B, M.Vacancy y h v) :
    ∃ D ⊆ B, B.card ≤ 2*D.card ∧ ∃ N c, Changes y h M N c ∧ c ≤ M.used.card ∧
      (∀ v ∈ ends D, N.Free v) ∧ (∀ t, C t → M.Free t → N.Free t) := by
  let A := B.filter (fun a => a.2.2 ∈ M.holes)
  have sub : A ⊆ B := filter_subset _ _
  by_cases many : B.card ≤ 2*A.card
  · refine ⟨A,sub,many,M,0,.nil _,Nat.zero_le _,?_,fun _ _ free => free⟩
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_holes.mp (mem_filter.mp ha).2
  have large : B.card ≤ 2*(B \ A).card := by
    have := card_sdiff_add_card_eq_card sub
    omega
  have inside : ends (B \ A) ⊆ ends B := image_mono _ sdiff_subset
  have starts : ends (B \ A) ⊆ M.starts y h := by
    intro v hv
    have slot := slots v (inside hv)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨mem,out⟩ := mem_sdiff.mp ha
    exact slot.resolve_left (fun free => out (mem_filter.mpr ⟨mem,mem_holes.mpr free⟩))
  obtain ⟨N,c,op⟩ := open_starts ok closed starts (fun _ hv => avoid _ (inside hv))
  exact ⟨B \ A,sdiff_subset,large,N,c,op.run,op.work,op.free,op.protect⟩

theorem Family.half (r : Family M x y h k B start trail) (ok : M.Valid x)
    (op : Stage M N x y h B start trail c) :
    ∃ D ⊆ B, B.card ≤ 2*D.card ∧ ∃ P j,
      Changes y h (restore M N x y B start trail) P j ∧ j ≤ M.used.card ∧
      P.Valid y ∧ P.used = M.used ∧ Packed D ∧ ∀ a ∈ D, P.Ready y k a := by
  obtain ⟨D,sub,large,P,j,run,cost,free,keep⟩ := open_half
    (r.restored ok op) (r.restored_closed ok op)
    (fun _ hv => r.ending ok hv) (fun _ hv => r.restore_vacancy ok op hv)
  have same : P.used = M.used := run.used
  refine ⟨D,sub,large,P,j,run,cost,run.valid (r.restored ok op),same,
    fun _ ha _ hb => r.pack ok (sub ha) (sub hb),?_⟩
  intro a ha
  have mem := sub ha
  have ne : a.2.1 ≠ a.2.2 := fun eq =>
    r.ending ok (mem_image_of_mem _ mem) (eq ▸ partner_guard mem)
  refine ⟨by rw [same]; exact r.fresh _ mem,
    keep _ (partner_guard mem) (r.restore_partner ok op mem),
    free _ (mem_image_of_mem _ ha),ne,?_⟩
  rw [← r.axis a mem]
  abel

def Execution (M F : Matching I G) (x y : I → G) (h k : G)
    (B D : Finset (Triple I G)) (start : Triple I G → G)
    (trail : Triple I G → List I) (z : ℕ) :=
  ∃ N P c j, Stage M N x y h B start trail c ∧
    Changes y h (restore M N x y B start trail) P j ∧
    P.Valid y ∧ Packed D ∧ (∀ a ∈ D, P.Ready y k a) ∧
    F = P.runBatch y k D.toList ∧ Exec y P F (P.batchWork y k D) ∧
    z = c+j+P.batchWork y k D

theorem two_reflections (r : Family M x y h k B start trail) (ok : M.Valid x) :
    ∃ D ⊆ B, B.card ≤ 2*D.card ∧ ∃ F z, Execution M F x y h k B D start trail z ∧
      F.Valid y ∧ F.used = M.used ∪ indices D ∧ F.used.card = M.used.card + D.card ∧
      z ≤ 3*M.used.card := by
  obtain ⟨N,c,op⟩ := r.opened ok
  obtain ⟨D,sub,large,P,j,run,cost,valid,same,pack,ready⟩ := r.half ok op
  have batch := batch_exec valid D.toList D.nodup_toList
    (by simpa using pack) (by simpa using ready)
  rw [toList_toFinset] at batch
  obtain ⟨exec,used,_⟩ := batch
  have dis : Disjoint M.used (indices D) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact r.fresh _ (sub ha) hi
  rw [same] at used
  refine ⟨D,sub,large,_,_,⟨N,P,c,j,op,run,valid,pack,ready,rfl,exec,rfl⟩,
    exec.valid valid,used,?_,?_⟩
  · rw [used,card_union_of_disjoint dis,pack.card_indices]
  · have one := op.work.trans (card_le_card (show (cut M x y B start trail).used ⊆ M.used
      from sdiff_subset))
    have third := batchWork_le valid pack ready
    rw [same] at third
    omega

theorem Family.trail_work (r : Family M x y h k B start trail)
    (simple : ∀ a ∈ B, (trail a).Nodup)
    (apart : (↑B : Set (Triple I G)).PairwiseDisjoint (fun a => (trail a).toFinset)) :
    ∑ a ∈ B, (trail a).length ≤ M.used.card := by
  have eq : ∑ a ∈ B, (trail a).length = ∑ a ∈ B, (trail a).toFinset.card :=
    sum_congr rfl fun a ha => (List.toFinset_card_of_nodup (simple a ha)).symm
  rw [eq,← card_biUnion apart]
  exact card_le_card r.sub

end ModularGame.Virtual
