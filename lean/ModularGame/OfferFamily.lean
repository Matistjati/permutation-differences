import ModularGame.OfferAssignment

/-!
# Turning compatible proposals into a single family of walks
-/
open Finset
noncomputable section
namespace ModularGame.Virtual
open Matching

variable {G I : Type*} [AddCommGroup G]
  {M : Matching I G} {x : I → G} {h k u w : G} {i : I}
  {S T : Finset G} {X : Finset I} {p : G → Offer I G}

def encode (p : G → Offer I G) (k w : G) : Triple I G :=
  ((p w).final,k-w,(p w).last)

def decode (k : G) (a : Triple I G) := k-a.2.1

def fromPoint (p : G → Offer I G) (k : G) (a : Triple I G) :=
  (p (decode k a)).start

def via (p : G → Offer I G) (k : G) (a : Triple I G) :=
  (p (decode k a)).steps

theorem decoded (p : G → Offer I G) (k w : G) : decode k (encode p k w) = w :=
  sub_sub_cancel k w

@[simp] theorem from_encode (p : G → Offer I G) (k w : G) :
    fromPoint p k (encode p k w) = (p w).start := by rw [fromPoint,decoded]

@[simp] theorem via_encode (p : G → Offer I G) (k w : G) :
    via p k (encode p k w) = (p w).steps := by rw [via,decoded]

theorem encoding (p : G → Offer I G) (k : G) : Function.Injective (encode p k) :=
  Function.LeftInverse.injective (decoded p k)

variable [DecidableEq G] [DecidableEq I]

def proposals (p : G → Offer I G) (k : G) (S : Finset G) := S.image (encode p k)

theorem mem_proposals {a : Triple I G} :
    a ∈ proposals p k S ↔ ∃ w ∈ S, encode p k w = a := mem_image

theorem touched_eq (p : G → Offer I G) (k : G) (S : Finset G) :
    touched (proposals p k S) (via p k) = usedSlots p S := by
  ext i
  rw [mem_touched,mem_usedSlots]
  constructor
  · rintro ⟨a,ha,hit⟩
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp ha
    exact ⟨w,hw,by simpa using hit⟩
  rintro ⟨w,hw,hit⟩
  exact ⟨_,mem_image_of_mem (encode p k) hw,by simpa using hit⟩

theorem sites_eq (p : G → Offer I G) (k w : G) (M : Matching I G) :
    vertices M (fromPoint p k) (via p k) (encode p k w) = (p w).sites M := by
  simp only [vertices,from_encode,via_encode,Offer.sites]

theorem subfamily {D : Finset (Triple I G)} (sub : D ⊆ proposals p k S) :
    ∃ T ⊆ S, proposals p k T = D := by
  refine ⟨D.image (decode k),?_,?_⟩
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp (sub ha)
    rwa [decoded]
  rw [proposals,image_image]
  apply Eq.trans _ image_id
  apply image_congr
  intro a ha
  obtain ⟨w,hw,rfl⟩ := mem_proposals.mp (sub ha)
  simp only [Function.comp_apply,decoded,id_eq]

variable [Fintype G]

theorem Chosen.spaced (a : Chosen M x h k X p S) :
    Disjoint ((proposals p k S).image (fromPoint p k)) ((usedSlots p S).image M.src) := by
  apply disjoint_left.mpr
  intro v hv hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hb
  obtain ⟨i,hi,eq⟩ := mem_image.mp hi
  obtain ⟨u,hu,visit⟩ := mem_usedSlots.mp hi
  rw [from_encode] at eq
  have same := a.vertex hu hw ((p u).site_mem M visit) (eq.symm ▸ (p w).start_mem M)
  subst u
  exact (a.ready w hw).clear (mem_image.mpr ⟨i,List.mem_toFinset.mpr visit,eq⟩)

theorem Chosen.family (a : Chosen M x h k X p S) :
    Family M x (x ∘ assign p S) h k (proposals p k S) (fromPoint p k) (via p k) := by
  constructor
  · rw [touched_eq]
    exact fun _ _ out => congrArg x (assign_off out)
  · intro b hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hb
    rw [from_encode,via_encode]
    exact reassign_route (a.ready w hw).walk (fun _ hit => congrArg x (a.owner hw hit))
  · intro b hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hb
    exact a.final hw
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hb
    rw [from_encode]
    exact (a.ready w hw).initial
  · intro b hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hb
    exact a.holes w hw
  · intro b hb c hc
    obtain ⟨u,hu,rfl⟩ := mem_proposals.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hc
    rw [sites_eq]
    exact a.avoid u hu w hw
  · rw [touched_eq]
    exact a.spaced
  · intro b hb c hc eq
    obtain ⟨u,hu,rfl⟩ := mem_proposals.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hc
    simp only [from_encode] at eq
    exact congrArg (encode p k) (a.vertex hu hw ((p u).start_mem M)
      (eq.symm ▸ (p w).start_mem M))
  · intro b hb c hc eq
    obtain ⟨u,hu,rfl⟩ := mem_proposals.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hc
    exact congrArg (encode p k) (sub_right_inj.mp eq)
  · intro b hb c hc eq
    obtain ⟨u,hu,rfl⟩ := mem_proposals.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hc
    change (p u).final = (p w).final at eq
    exact congrArg (encode p k) (a.index hu hw (p u).final_mem (eq.symm ▸ (p w).final_mem))
  · intro b hb
    obtain ⟨w,hw,rfl⟩ := mem_proposals.mp hb
    change (p w).last + x (assign p S (p w).final) + (k-w) = k
    rw [assign_off (fun hit => a.final hw (a.sub hit)),(a.ready w hw).finish,add_sub_cancel]

end ModularGame.Virtual
