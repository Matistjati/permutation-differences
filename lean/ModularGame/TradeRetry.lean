import ModularGame.Retry
import ModularGame.TradeCost

/-!
# Sampling vacant destinations in the exchange lemma

Sampling a reflection and a vacant destination tests eligibility
before doing any path traversal. A bijection to the hole experiment
allows the path charges to be averaged there.
-/
open Finset Filter
noncomputable section
namespace ModularGame.Trade
open Matching Mixing

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {M : Matching I G} {x : I → G} {i j : I} {A : Finset I}
  {f : G → G → G} {p : G × G}

def draws (M : Matching I G) (x : I → G) := (univ : Finset G) ×ˢ M.vacant x

def freeTest (M : Matching I G) (x : I → G) (j : I) (A : Finset I) :=
  (draws M x).filter (fun p => p.1-p.2 ∈ startsFor M x j A)

def toVacant (f : G → G → G) (p : G × G) := (p.1,p.1-f p.1 p.2)

theorem bijection (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h)) :
    Set.InjOn (toVacant f) ↑(events M) ∧ (events M).image (toVacant f) = draws M x := by
  have inj : Set.InjOn (toVacant f) ↑(events M) := by
    rintro ⟨h,s⟩ hs ⟨k,t⟩ ht eq
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact Prod.ext rfl ((pair h).inj ok (mem_product.mp hs).2 (mem_product.mp ht).2
      (sub_right_inj.mp e))
  refine ⟨inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    obtain ⟨⟨h,s⟩,hs,rfl⟩ := mem_image.mp hp
    have mem : f h s ∈ M.starts x h := by
      rw [← (pair h).image ok]
      exact mem_image_of_mem _ (mem_product.mp hs).2
    rw [starts_eq] at mem
    obtain ⟨z,hz,eq⟩ := mem_image.mp mem
    apply mem_product.mpr
    refine ⟨mem_univ _,?_⟩
    change h-f h s ∈ M.vacant x
    rwa [← eq,sub_sub_cancel]
  · rw [card_image_iff.mpr inj,draws,card_product,card_univ,ok.card_vacant,event_card]

theorem draw_accepts (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (j : I) (A : Finset I) (hp : p ∈ events M) :
    toVacant f p ∈ freeTest M x j A ↔ p ∈ accepted M x j A f := by
  have mem : toVacant f p ∈ draws M x := by
    rw [← (bijection ok pair).2]
    exact mem_image_of_mem _ hp
  rw [freeTest,mem_filter,accepted,mem_filter,and_iff_right mem,and_iff_right hp]
  change p.1-(p.1-f p.1 p.2) ∈ _ ↔ _
  rw [sub_sub_cancel]

theorem retry (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (j : I) (A : Finset I) (fee : ℝ) (pay : G × G → ℝ) (t : ℕ) :
    Retry.truncate (draws M x) (freeTest M x j A) fee pay t =
      Retry.truncate (events M) (accepted M x j A f) fee (pay ∘ toVacant f) t :=
  Retry.reindex (bijection ok pair).1 (bijection ok pair).2
    (fun _ hp => draw_accepts ok pair j A hp) fee pay t

theorem uniform_limit (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (pos : 0 < M.holes.card) (hi : i ∈ A) (j : I) :
    Tendsto (Retry.truncate (draws M x) (freeTest M x j A) 0
      (fun p => if p.1-p.2 = source M x i j then 1 else 0)) atTop
      (nhds (1/(A.card:ℝ))) := by
  have c := count ok pair sub j
  have mem : accepted M x j A f ⊆ events M := filter_subset _ _
  have ap : 0 < A.card := card_pos.mpr ⟨i,hi⟩
  have hp : 0 < (accepted M x j A f).card := by rw [c]; positivity
  have h := Retry.event mem hp (fun p => f p.1 p.2 = source M x i j)
  rw [each ok pair hi j,c,Nat.cast_mul] at h
  have eq : (M.holes.card:ℝ) / (M.holes.card * (A.card:ℝ)) = 1/A.card := by
    field_simp
  rw [eq] at h
  rw [funext (retry ok pair j A 0 _)]
  simpa only [Function.comp_def,toVacant,sub_sub_cancel] using h

theorem retry_mean (ok : M.Valid x) (pair : ∀ h, M.Pairing x h (f h))
    (sub : A ⊆ M.used) (j : I) :
    Retry.mean (events M) (accepted M x j A f) 1 (fun p => charge M x p) ≤
      (Fintype.card G:ℝ)^2 / (M.holes.card * (A.card:ℝ)) := by
  rw [Retry.mean,mul_one]
  exact mean_cost ok pair sub j

end ModularGame.Trade
