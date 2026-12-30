import ModularGame.Convolution.Ladder
import ModularGame.Convolution.Roots

/-!
# Enumerating the extensions of a character

A character restricts to the old group. Dividing its value at the
new generator by the chosen d-th root gives a d-th root of unity.
The resulting pair of indices identifies the character, and the
cardinality equality proves that all such pairs occur.
-/
open Finset
noncomputable section
namespace ModularGame.Convolution.Step

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [Fintype K] {d : ℕ}
  (E : Step G K d)

def restrict (ψ : Dual G) : Dual K := ψ.compAddMonoidHom E.incl

def twistCode (χ : Dual K) := (code χ E.carry).val

def twist (χ : Dual K) := ω (d*Fintype.card K) ^ E.twistCode χ

omit [Fintype K] in
theorem dp (E : Step G K d) : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) E.two

theorem twist_ne (χ : Dual K) : E.twist χ ≠ 0 := pow_ne_zero _ (ω_ne _)

theorem twist_pow (χ : Dual K) : (E.twist χ)^d=χ E.carry := by
  rw [twist,← pow_mul,Nat.mul_comm (E.twistCode χ),pow_mul,ω_left E.dp]
  exact decode _ _

theorem root_ratio (ψ : Dual G) : (ψ E.g / E.twist (E.restrict ψ))^d=1 := by
  rw [div_pow,E.twist_pow,← ψ.map_nsmul_eq_pow,E.wrap]
  change ψ (E.incl E.carry) / ψ (E.incl E.carry) = 1
  apply div_self
  change E.restrict ψ E.carry ≠ 0
  rw [← E.twist_pow]
  exact pow_ne_zero _ (E.twist_ne _)

def tag (ψ : Dual G) : Fin d := (numbered E.dp (E.root_ratio ψ)).choose

theorem generator (ψ : Dual G) :
    ψ E.g = E.twist (E.restrict ψ)*ω d^(E.tag ψ).val := by
  have eq : ω d^(E.tag ψ).val = ψ E.g / E.twist (E.restrict ψ) :=
    (numbered E.dp (E.root_ratio ψ)).choose_spec
  exact ((eq_div_iff (E.twist_ne _)).mp eq).symm.trans (mul_comm _ _)

def address (ψ : Dual G) := (E.restrict ψ,E.tag ψ)

theorem address_injective : Function.Injective E.address := by
  intro ψ φ eq
  have hr : E.restrict ψ = E.restrict φ := congrArg Prod.fst eq
  have ht : E.tag ψ = E.tag φ := congrArg Prod.snd eq
  have hg : ψ E.g = φ E.g := by rw [E.generator ψ,E.generator φ,hr,ht]
  ext y : 1
  obtain ⟨⟨j,x⟩,rfl⟩ := E.table.surjective y
  have hx : ψ (E.incl x)=φ (E.incl x) := DFunLike.congr_fun hr x
  rw [E.entry,ψ.map_add_eq_mul,φ.map_add_eq_mul,ψ.map_nsmul_eq_pow,φ.map_nsmul_eq_pow,hg,hx]

variable [Fintype G]

def rows : Dual K × Fin d ≃ Dual G :=
  (Equiv.ofBijective E.address (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨E.address_injective,?_⟩
    simp only [Dual,AddChar.card_eq,Fintype.card_prod,Fintype.card_fin,E.card,mul_comm])).symm

theorem rows_address (χ : Dual K) (t : Fin d) :
    E.address (E.rows (χ,t)) = (χ,t) := E.rows.symm_apply_apply _

theorem factor (χ : Dual K) (t j : Fin d) (x : K) :
    E.rows (χ,t) (E.table (j,x)) =
      (E.twist χ * ω d^t.val)^j.val * χ x := by
  have hr : E.restrict (E.rows (χ,t))=χ := congrArg Prod.fst (E.rows_address χ t)
  have ht : E.tag (E.rows (χ,t))=t := congrArg Prod.snd (E.rows_address χ t)
  have hx : E.rows (χ,t) (E.incl x)=χ x := DFunLike.congr_fun hr x
  rw [E.entry,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow,E.generator,hr,ht,hx]

theorem next_code (χ : Dual K) (t j : Fin d) (x : K) :
    (code (E.rows (χ,t)) (E.table (j,x))).val =
      ((E.twistCode χ+Fintype.card K*t.val)*j.val + d*(code χ x).val) % Fintype.card G := by
  apply code_eq
  rw [E.factor,E.card,pow_add,pow_mul,pow_add,pow_mul,pow_mul,
    ω_right Fintype.card_pos,ω_left E.dp,decode]
  rfl

end ModularGame.Convolution.Step
