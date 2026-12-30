import ModularGame.Long.Visits
import ModularGame.WalkReduce

/-!
# Loop-erased routes through occupied destinations

A line records an upper bound on the occurrences and destinations
used by a reduced route. Bounds are preserved under extension by
one fresh label, including when a loop is erased.
-/
open Finset
noncomputable section
namespace ModularGame.Long
open Virtual Matching Flow.Split Samples

variable {α G I : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G] [DecidableEq I]
  {M : Matching I G} {x : I → G} {σ : Equiv.Perm G}
  {t v w h : G} {X Y : Finset I} {V W U : Finset G} {a : I} {j : ℕ}

def Line (M : Matching I G) (x : I → G) (σ : Equiv.Perm G)
    (t v : G) (X : Finset I) (V : Finset G) :=
  ∃ L f, Reduced M x t v L f ∧ ∀ i ∈ L, f i ∈ X ∧ σ (M.src i) ∈ V

omit [DecidableEq G] [Fintype G] in
theorem Line.nil (M : Matching I G) (x : I → G) (σ : Equiv.Perm G) (t : G) :
    Line M x σ t t ∅ ∅ :=
  ⟨[],id,reduced_nil _ _ _,by simp⟩

omit [DecidableEq G] [Fintype G] in
theorem Line.mono (l : Line M x σ t v X V) (xsub : X ⊆ Y) (vsub : V ⊆ W) :
    Line M x σ t v Y W := by
  obtain ⟨L,f,p,q⟩ := l
  exact ⟨L,f,p,fun i hi => ⟨xsub (q i hi).1,vsub (q i hi).2⟩⟩

theorem Line.advance (l : Line M x σ t v X V) (ext : Extends M x σ)
    (fresh : a ∉ X) (step : v + x a = w) (occupied : w ∉ M.vacant x) :
    Line M x σ t (σ.symm w) (insert a X) (insert w V) := by
  obtain ⟨L,f,p,q⟩ := l
  have mem : w ∈ M.used.image (M.dest x) :=
    not_not.mp fun out => occupied (mem_compl.mpr out)
  obtain ⟨i,hi,eq⟩ := mem_image.mp mem
  have owner : σ (M.src i) = w := (ext i hi).trans eq
  have distinct (k : I) (hk : k ∈ L) : f k ≠ a :=
    fun h => fresh (h ▸ (q k hk).1)
  obtain ⟨K,g,res,_,sub⟩ := p.extend hi (step.trans eq.symm) distinct
  rw [σ.symm_apply_eq.mpr owner.symm]
  refine ⟨K,g,res,?_⟩
  intro k hk
  rcases sub k hk with ⟨rfl,new⟩ | ⟨old,keep⟩
  · exact ⟨mem_insert.mpr (Or.inl new),mem_insert.mpr (Or.inl owner)⟩
  rw [keep]
  exact ⟨mem_insert_of_mem (q k old).1,mem_insert_of_mem (q k old).2⟩

def footprint (σ : Equiv.Perm G) (t : G) (V : Finset G) := insert t (V.image σ.symm)

theorem Line.close (l : Line M x σ t v X V) (start : t ∈ M.starts x h)
    (fresh : a ∉ X) (avail : insert a X ⊆ Y) (eq : v + x a = w) :
    ∃ o : Offer I G, o.Valid M x h Y w ∧ o.labels ⊆ insert a X ∧
      o.sites M ⊆ footprint σ t V ∧ o.start = t ∧ o.last = v ∧ o.final = a := by
  obtain ⟨L,f,p,q⟩ := l
  let o : Offer I G := ⟨t,L,v,a,f⟩
  have lab : L.toFinset.image f ⊆ X := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (q _ (List.mem_toFinset.mp hi)).1
  have labels : o.labels ⊆ insert a X := insert_subset_insert a lab
  refine ⟨o,⟨p.walk,start,?_,p.simple,labels.trans avail,p.inj,fun h => fresh (lab h),eq⟩,
    labels,insert_subset_insert t ?_,rfl,rfl,rfl⟩
  · intro hit
    obtain ⟨i,hi,e⟩ := mem_image.mp hit
    exact p.clear i (List.mem_toFinset.mp hi) e
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  exact mem_image.mpr ⟨_,(q i (List.mem_toFinset.mp hi)).2,σ.symm_apply_apply _⟩

def labels (f : α → I) (e : Packet α j) := univ.image (fun i => f (e i))
def initialVisits (σ : Equiv.Perm G) (y : α → G) (t : G) (e : Packet α j) :=
  univ.image (visit σ y t e)

variable {f : α → I} {y : α → G}

theorem packet (ext : Extends M x σ) (inj : Function.Injective f)
    (values : ∀ a, x (f a) = y a) (sub : M.vacant x ⊆ U)
    {e : Packet α j} (alive : Alive U σ y t e) (last : endpoint σ y t j e ∉ U) :
    Line M x σ t (σ.symm (endpoint σ y t j e)) (labels f e) (initialVisits σ y t e) := by
  induction j with
  | zero =>
    have step : t + x (f (e 0)) = endpoint σ y t 0 e := by rw [values]; rfl
    apply ((Line.nil M x σ t).advance ext (notMem_empty _) step (fun h => last (sub h))).mono
    · exact insert_subset (mem_image_of_mem _ (mem_univ 0)) (empty_subset _)
    · exact insert_subset (mem_image.mpr ⟨Fin.last 0,mem_univ _,finish _ _ _ _⟩) (empty_subset _)
  | succ j ih =>
    let e' : Packet α j := Fin.init e
    have old := ih alive.init alive.last
    have step : σ.symm (endpoint σ y t j e') + x (f (e (Fin.last (j+1)))) =
        endpoint σ y t (j+1) e := by rw [values]; rfl
    have fresh : f (e (Fin.last (j+1))) ∉ labels f e' := by
      intro hit
      obtain ⟨i,_,eq⟩ := mem_image.mp hit
      exact alive.fresh i (inj eq)
    apply (old.advance ext fresh step (fun h => last (sub h))).mono
    · refine insert_subset (mem_image.mpr ⟨Fin.last (j+1),mem_univ _,rfl⟩) ?_
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨i.castSucc,mem_univ _,rfl⟩
    refine insert_subset (mem_image.mpr ⟨Fin.last (j+1),mem_univ _,finish _ _ _ _⟩) ?_
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨i.castSucc,mem_univ _,by rw [visit,position_init]; rfl⟩

end ModularGame.Long
