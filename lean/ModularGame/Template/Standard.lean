import ModularGame.Template.Parameters
import ModularGame.Template.ScaleFacts

/-!
# Instantiating template correction at the global scales
-/
namespace ModularGame.Template.Scales
open ScaleFacts Few

def standard {n T w Λ L M F : ℕ} (lo : n ≤ T^5) (hi : T^5 ≤ 32*n)
    (wp : 1024 ≤ w) (big : n < 2^w) (base : w^200 ≤ Λ) (room : Λ^100 ≤ T)
    (len : L=T*Λ^10) (cut : M=n ⌈/⌉ L^2) (bottom : L^2 ≤ F) (top : F ≤ M) :
    Scales n := by
  let D := n ⌈/⌉ L^4
  obtain ⟨floor,w2,slack⟩ := basic wp base room len
  have lp : 0 < L := by omega
  have gap := fourth hi wp base room len
  have small : L^4 ≤ n := by omega
  have np := (pow_pos lp 4).trans_le small
  have dp : 0 < D := ceil_pos (pow_pos lp 4) np
  have low : n ≤ D*L^4 := ceil_lower (pow_pos lp 4) _
  have bound : D*L^4 ≤ 2*n := (ceil_upper n _).trans (by omega)
  have size := cutoff lp cut low
  have Λp : 0 < Λ := by have := large wp base; omega
  have wpos : 0 < w := by omega
  refine ⟨L,D,M,F,w,Λ^2*w^54,by omega,big,by omega,by positivity,dp,bound,?_,
    bottom,top,?_,template_small lo wp base room len bound,
    mixed w2 wp gap,trading floor dp w2 size slack bound⟩
  · rw [mul_assoc]; omega
  rw [mul_assoc]; omega

end ModularGame.Template.Scales
