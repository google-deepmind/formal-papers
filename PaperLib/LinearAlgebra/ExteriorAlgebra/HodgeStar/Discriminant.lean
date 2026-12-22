module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Volume Discriminant and Exterior-Power Hodge Star Identities

For a finite free `R`-module `M` carrying a bijective bilinear form `B : LinearMap.BilinForm R M`
and a top-degree volume isomorphism `vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R`, this module
defines the volume discriminant `exteriorPower.volumeDiscriminant B vol`, proves its invertibility,
and establishes characteristic-free discriminant Hodge star identities on exterior powers:
contraction–Hodge intertwining, the double Hodge star law, scaled isometry, complementary wedge
formulas, unit-discriminant specializations, and adjoint contraction via the Hodge star.

## Main declarations

- `exteriorPower.volumeDiscriminant`, `exteriorPower.volumeDiscriminant_def`,
  `exteriorPower.exteriorAlgebra_vol_symm_one`
- `exteriorPower.exteriorPower_hodgeStar_apply`,
  `exteriorPower.volumeDiscriminant_mul_vol_hodgeStar_one`,
  `exteriorPower.isUnit_volumeDiscriminant`, `exteriorPower.volumeDiscriminant_smul_hodgeStar_one`,
  `exteriorPower.inv_unit_volumeDiscriminant_smul_vol_symm_one`, `exteriorPower.hodgeStar_top`
- `exteriorPower.koszulDifferential_hodgeStar`, `exteriorPower.contractLeft_hodgeStar`,
  `exteriorPower.contractLeft_hodgeStar_wedge`
- `exteriorPower.volumeDiscriminant_smul_hodgeStar_hodgeStar`,
  `exteriorPower.volumeDiscriminant_mul_exteriorPower_hodgeStar`,
  `exteriorPower.volumeDiscriminant_smul_coe_mul_hodgeStar`,
  `exteriorPower.volumeDiscriminant_smul_wedge_hodgeStar`
- `exteriorPower.hodgeStar_hodgeStar_of_volumeDiscriminant_eq_one`,
  `exteriorPower.exteriorPower_hodgeStar_of_volumeDiscriminant_eq_one`,
  `exteriorPower.coe_mul_hodgeStar_of_volumeDiscriminant_eq_one`
- `exteriorPower.koszulDifferential_eq_volumeDiscriminant_smul`,
  `exteriorPower.contractLeft_eq_volumeDiscriminant_smul`,
  `exteriorPower.inv_unit_volumeDiscriminant_smul_koszulDifferential_eq`,
  `exteriorPower.inv_unit_volumeDiscriminant_smul_contractLeft_eq`
-/

@[expose] public section

namespace exteriorPower

section VolumeDiscriminant

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (B : LinearMap.BilinForm R M) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)

/-- **Volume discriminant** `Δ(B, vol) = B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)`.
-/
noncomputable def volumeDiscriminant : R :=
  B.exteriorPower (Module.finrank R M) (vol.symm 1) (vol.symm 1)

/-- Definitional unfolding of `exteriorPower.volumeDiscriminant`. -/
theorem volumeDiscriminant_def :
    volumeDiscriminant B vol = B.exteriorPower (Module.finrank R M) (vol.symm 1) (vol.symm 1) :=
  rfl

/-- On `(vol.symm 1 : ExteriorAlgebra R M)`, `B.exteriorAlgebra` equals `volumeDiscriminant`. -/
theorem exteriorAlgebra_vol_symm_one :
    B.exteriorAlgebra (vol.symm 1 : ExteriorAlgebra R M) (vol.symm 1 : ExteriorAlgebra R M) =
      volumeDiscriminant B vol := B.exteriorAlgebra_coe_same (vol.symm 1) (vol.symm 1)

private theorem eq_vol_smul_symm_one (z : ⋀[R]^(Module.finrank R M) M) :
    z = vol z • vol.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, vol.symm_apply_apply]

private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, (even_two_mul n).neg_one_pow]

end VolumeDiscriminant

section HodgeStarGeneral

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M]

/-- Pairing `B.exteriorPower l` with `hodgeStar B hB vol hkl x` gives `wedgePairing vol hkl x y`. -/
@[grind =]
theorem exteriorPower_hodgeStar_apply (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) {k l : ℕ} (hkl : k + l = Module.finrank R M)
    (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) y = wedgePairing vol hkl x y :=
  LinearMap.congr_fun (by simp : B.exteriorPower l (hodgeStar B hB vol hkl x) =
    wedgePairing vol hkl x) y

/-- **Volume discriminant inverse formula**: `volumeDiscriminant B vol * vol (⋆_{0, m}(1)) = 1`. -/
theorem volumeDiscriminant_mul_vol_hodgeStar_one (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) :
    volumeDiscriminant B vol * vol (hodgeStar B hB vol (zero_add (Module.finrank R M)) 1) = 1 := by
  set s₀ := hodgeStar B hB vol (zero_add (Module.finrank R M)) 1
  have hpair : B.exteriorPower (Module.finrank R M) s₀ (vol.symm 1) = 1 := by
    rw [exteriorPower_hodgeStar_apply,
      wedgePairing_apply_eq_of_coe_mul_eq vol (zero_add _) 1 (vol.symm 1) (vol.symm 1) (by simp),
      vol.apply_symm_apply]
  conv_lhs at hpair => rw [eq_vol_smul_symm_one vol s₀]
  rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, ← volumeDiscriminant_def] at hpair

/-- **Invertibility of the volume discriminant**: `volumeDiscriminant B vol` is a unit of `R`. -/
theorem isUnit_volumeDiscriminant (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) : IsUnit (volumeDiscriminant B vol) :=
  IsUnit.of_mul_eq_one _ (volumeDiscriminant_mul_vol_hodgeStar_one B hB vol)

/-- Scaling `⋆_{0, m}(1)` by `volumeDiscriminant B vol` recovers `vol.symm 1`. -/
theorem volumeDiscriminant_smul_hodgeStar_one (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) :
    volumeDiscriminant B vol • hodgeStar B hB vol (zero_add (Module.finrank R M)) 1 =
      vol.symm 1 := by
  set s₀ := hodgeStar B hB vol (zero_add (Module.finrank R M)) 1
  conv_lhs => rw [eq_vol_smul_symm_one vol s₀]
  rw [smul_smul, volumeDiscriminant_mul_vol_hodgeStar_one B hB vol, one_smul]

/-- `⋆_{0, m}(1)` equals `(isUnit_volumeDiscriminant B hB vol).unit⁻¹ • vol.symm 1`. -/
theorem inv_unit_volumeDiscriminant_smul_vol_symm_one (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) :
    (isUnit_volumeDiscriminant B hB vol).unit⁻¹ • vol.symm 1 =
      hodgeStar B hB vol (zero_add (Module.finrank R M)) 1 := by
  rw [← volumeDiscriminant_smul_hodgeStar_one B hB vol, Units.smul_def, smul_smul,
    IsUnit.val_inv_mul, one_smul]

/-- In top degree `Module.finrank R M`, `hodgeStar` sends `z` to `vol z • (1 : ⋀[R]^0 M)`. -/
theorem hodgeStar_top (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hm0 : Module.finrank R M + 0 = Module.finrank R M) (z : ⋀[R]^(Module.finrank R M) M) :
    hodgeStar B hB vol hm0 z = vol z • (1 : ⋀[R]^0 M) := by
  apply (B.bijective_exteriorPower 0 hB).injective
  refine LinearMap.ext_on (ιMulti_span R 0 M) ?_; rintro _ ⟨v, rfl⟩
  have hv1 : ιMulti R 0 v = (1 : ⋀[R]^0 M) := Subtype.ext (by simp)
  rw [hv1, exteriorPower_hodgeStar_apply,
    wedgePairing_apply_eq_of_coe_mul_eq vol hm0 z 1 z (by simp), map_smul, LinearMap.smul_apply,
    smul_eq_mul, ← hv1, B.exteriorPower_ιMulti_ιMulti 0 v v, Matrix.det_fin_zero, mul_one]

/-- **Contraction–Hodge intertwining** in `⋀[R]^l M` for symmetric `B`. -/
theorem koszulDifferential_hodgeStar {B : LinearMap.BilinForm R M} (hB : Function.Bijective B)
    (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) (u : M) {k l : ℕ}
    (hk1l : k + 1 + l = Module.finrank R M) (hkl1 : k + (l + 1) = Module.finrank R M)
    (x : ⋀[R]^k M) :
    TauCeti.koszulDifferential (B u) l (hodgeStar B hB vol hkl1 x) =
      (-1 : R) ^ k • hodgeStar B hB vol hk1l (TauCeti.ExteriorAlgebra.wedgeLeft u k x) := by
  apply (B.bijective_exteriorPower l hB).injective; refine LinearMap.ext fun y ↦ ?_
  rw [show B u = B.flip u from LinearMap.ext fun v ↦ hBsymm.eq u v,
    ← B.exteriorPower_wedgeLeft_right u l, exteriorPower_hodgeStar_apply, map_smul,
    LinearMap.smul_apply, exteriorPower_hodgeStar_apply, smul_eq_mul]
  let w₂ : ⋀[R]^(Module.finrank R M) M :=
    ⟨(TauCeti.ExteriorAlgebra.wedgeLeft u k x : ExteriorAlgebra R M) * y,
      hk1l ▸ SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.wedgeLeft u k x).property y.property⟩
  let w₁ : ⋀[R]^(Module.finrank R M) M :=
    ⟨(x : ExteriorAlgebra R M) * (TauCeti.ExteriorAlgebra.wedgeLeft u l y : ExteriorAlgebra R M),
      hkl1 ▸ SetLike.mul_mem_graded x.property (TauCeti.ExteriorAlgebra.wedgeLeft u l y).property⟩
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol hkl1 x _ w₁ rfl,
    wedgePairing_apply_eq_of_coe_mul_eq vol hk1l _ y w₂ rfl]
  have hw : w₁ = (-1 : R) ^ k • w₂ := Subtype.ext <| by
    simp only [w₁, w₂, SetLike.val_smul, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
    have hswap : (x : ExteriorAlgebra R M) * ExteriorAlgebra.ι R u =
        (-1 : R) ^ k • (ExteriorAlgebra.ι R u * (x : ExteriorAlgebra R M)) := by
      calc
        (x : ExteriorAlgebra R M) * ExteriorAlgebra.ι R u
          = ((-1 : R) ^ k * (-1 : R) ^ k) • ((x : ExteriorAlgebra R M) * ExteriorAlgebra.ι R u) :=
              by rw [neg_one_pow_mul_self (R := R), one_smul]
        _ = (-1 : R) ^ k • (ExteriorAlgebra.ι R u * (x : ExteriorAlgebra R M)) := by
              rw [mul_smul, ← ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul x.property u]
    rw [← mul_assoc, hswap, smul_mul_assoc]
  rw [hw, map_smul, smul_eq_mul]

/-- Coerced `ExteriorAlgebra R M` form of contraction–Hodge intertwining via `wedgeLeft`. -/
theorem contractLeft_hodgeStar {B : LinearMap.BilinForm R M} (hB : Function.Bijective B)
    (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) (u : M) {k l : ℕ}
    (hk1l : k + 1 + l = Module.finrank R M) (hkl1 : k + (l + 1) = Module.finrank R M)
    (x : ⋀[R]^k M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u)
        (hodgeStar B hB vol hkl1 x : ExteriorAlgebra R M) =
      (-1 : R) ^ k •
        (hodgeStar B hB vol hk1l (TauCeti.ExteriorAlgebra.wedgeLeft u k x) :
          ExteriorAlgebra R M) := by
  simpa only [TauCeti.coe_koszulDifferential_apply, SetLike.val_smul] using
    congrArg Subtype.val (koszulDifferential_hodgeStar hB hBsymm vol u hk1l hkl1 x)

/-- Coerced `ExteriorAlgebra R M` form of contraction–Hodge intertwining via
`exteriorPower.wedge R M 1 k (exteriorPower.ιMulti R 1 ![u]) x`. -/
theorem contractLeft_hodgeStar_wedge {B : LinearMap.BilinForm R M} (hB : Function.Bijective B)
    (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) (u : M) {k l : ℕ}
    (h1kl : 1 + k + l = Module.finrank R M) (hkl1 : k + (l + 1) = Module.finrank R M)
    (x : ⋀[R]^k M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u)
        (hodgeStar B hB vol hkl1 x : ExteriorAlgebra R M) =
      (-1 : R) ^ k •
        (hodgeStar B hB vol h1kl (wedge R M 1 k (ιMulti R 1 ![u]) x) : ExteriorAlgebra R M) := by
  have hk1l : k + 1 + l = Module.finrank R M := by omega
  rw [contractLeft_hodgeStar hB hBsymm vol u hk1l hkl1 x]; congr 1
  refine congrArg Subtype.val <|
    (B.bijective_exteriorPower l hB).injective (LinearMap.ext fun y ↦ ?_)
  rw [exteriorPower_hodgeStar_apply, exteriorPower_hodgeStar_apply]
  let z : ⋀[R]^(Module.finrank R M) M :=
    ⟨(TauCeti.ExteriorAlgebra.wedgeLeft u k x : ExteriorAlgebra R M) * y,
      hk1l ▸ SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.wedgeLeft u k x).property y.property⟩
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol hk1l _ y z rfl,
    wedgePairing_apply_eq_of_coe_mul_eq vol h1kl _ y z]
  simp [z, ExteriorAlgebra.ιMulti_succ_apply]

private lemma wedgePairing_koszulDifferential_left (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (φ : Module.Dual R M) {k l : ℕ} (hlk : l + (k + 1) = Module.finrank R M)
    (hl1k : l + 1 + k = Module.finrank R M) (s : ⋀[R]^(l + 1) M) (w : ⋀[R]^(k + 1) M) :
    wedgePairing vol hlk (TauCeti.koszulDifferential φ l s) w =
      (-1 : R) ^ l * wedgePairing vol hl1k s (TauCeti.koszulDifferential φ k w) := by
  have hleibniz : (TauCeti.koszulDifferential φ l s : ExteriorAlgebra R M) *
      (w : ExteriorAlgebra R M) = (-1 : R) ^ l •
        ((s : ExteriorAlgebra R M) *
          (TauCeti.koszulDifferential φ k w : ExteriorAlgebra R M)) := by
    rw [TauCeti.coe_koszulDifferential_apply, TauCeti.coe_koszulDifferential_apply]
    have hvanish : (s : ExteriorAlgebra R M) * (w : ExteriorAlgebra R M) = 0 :=
      congrArg Subtype.val (eq_zero_of_finrank_lt (R := R) (M := M) ((l + 1) + (k + 1))
        (by omega) ⟨(s : ExteriorAlgebra R M) * (w : ExteriorAlgebra R M),
          SetLike.mul_mem_graded s.property w.property⟩)
    have hc := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ) hvanish
    rw [map_zero, CliffordAlgebra.contractLeft_mul,
      TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower s.property, pow_succ, mul_neg_one,
      neg_smul, neg_mul, ← sub_eq_add_neg, smul_mul_assoc] at hc
    exact sub_eq_zero.mp hc
  let p₂ : ⋀[R]^(Module.finrank R M) M :=
    ⟨(s : ExteriorAlgebra R M) * (TauCeti.koszulDifferential φ k w : ExteriorAlgebra R M),
      hl1k ▸ SetLike.mul_mem_graded s.property (TauCeti.koszulDifferential φ k w).property⟩
  let p₁ : ⋀[R]^(Module.finrank R M) M :=
    ⟨(TauCeti.koszulDifferential φ l s : ExteriorAlgebra R M) * (w : ExteriorAlgebra R M),
      hlk ▸ SetLike.mul_mem_graded (TauCeti.koszulDifferential φ l s).property w.property⟩
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol hlk _ w p₁ rfl,
    wedgePairing_apply_eq_of_coe_mul_eq vol hl1k s _ p₂ rfl,
    show p₁ = (-1 : R) ^ l • p₂ from Subtype.ext hleibniz, map_smul, smul_eq_mul]

private lemma volumeDiscriminant_smul_hodgeStar_hodgeStar_wedgeLeft {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + 1 + l = Module.finrank R M) (hlk : l + (k + 1) = Module.finrank R M)
    (hkl1 : k + (l + 1) = Module.finrank R M) (hl1k : l + 1 + k = Module.finrank R M)
    (u : M) (z : ⋀[R]^k M)
    (hz : volumeDiscriminant B vol • hodgeStar B hB vol hl1k (hodgeStar B hB vol hkl1 z) =
      (-1 : R) ^ (k * (l + 1)) • z) :
    volumeDiscriminant B vol •
        hodgeStar B hB vol hlk (hodgeStar B hB vol hkl (TauCeti.ExteriorAlgebra.wedgeLeft u k z)) =
      (-1 : R) ^ ((k + 1) * l) • TauCeti.ExteriorAlgebra.wedgeLeft u k z := by
  apply (B.bijective_exteriorPower (k + 1) hB).injective; refine LinearMap.ext fun w ↦ ?_
  set s := hodgeStar B hB vol hkl1 z
  have hstar_uz : hodgeStar B hB vol hkl (TauCeti.ExteriorAlgebra.wedgeLeft u k z) =
      (-1 : R) ^ k • TauCeti.koszulDifferential (B u) l s := by
    rw [koszulDifferential_hodgeStar hB hBsymm vol u hkl hkl1 z, smul_smul,
      neg_one_pow_mul_self (R := R), one_smul]
  rw [hstar_uz, map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    exteriorPower_hodgeStar_apply, wedgePairing_koszulDifferential_left vol (B u) hlk hl1k s w,
    ← exteriorPower_hodgeStar_apply B hB vol hl1k s, smul_eq_mul, smul_eq_mul, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  have hih' : volumeDiscriminant B vol *
      B.exteriorPower k (hodgeStar B hB vol hl1k s) (TauCeti.koszulDifferential (B u) k w) =
      (-1 : R) ^ (k * (l + 1)) *
        B.exteriorPower (k + 1) (TauCeti.ExteriorAlgebra.wedgeLeft u k z) w := by
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← B.exteriorPower_wedgeLeft_left u k z w] using
      congrArg (fun q ↦ B.exteriorPower k q (TauCeti.koszulDifferential (B u) k w)) hz
  rw [← show (-1 : R) ^ k * (-1 : R) ^ l * (-1 : R) ^ (k * (l + 1)) = (-1 : R) ^ ((k + 1) * l) by
    rw [← pow_add, ← pow_add, show k + l + k * (l + 1) = (k + 1) * l + 2 * k by ring,
      pow_add, (even_two_mul k).neg_one_pow, mul_one]]
  linear_combination (-1 : R) ^ k * (-1 : R) ^ l * hih'

/-- **Discriminant double Hodge star law**:
`volumeDiscriminant B vol • ⋆_{l, k}(⋆_{k, l}(x)) = (-1)^(k * l) • x`. -/
theorem volumeDiscriminant_smul_hodgeStar_hodgeStar {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = Module.finrank R M) (hlk : l + k = Module.finrank R M)
    (x : ⋀[R]^k M) :
    volumeDiscriminant B vol • hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  induction k generalizing l with
  | zero =>
    have hl : l = Module.finrank R M := by omega
    subst hl
    let L : ⋀[R]^0 M →ₗ[R] ⋀[R]^0 M := volumeDiscriminant B vol •
      (hodgeStar B hB vol hlk).toLinearMap.comp (hodgeStar B hB vol hkl).toLinearMap
    let Rmap : ⋀[R]^0 M →ₗ[R] ⋀[R]^0 M := (-1 : R) ^ (0 * Module.finrank R M) • LinearMap.id
    change L x = Rmap x; suffices hLR : L = Rmap by rw [hLR]
    refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    have hv1 : ιMulti R 0 v = (1 : ⋀[R]^0 M) := Subtype.ext (by simp)
    simp only [L, Rmap, LinearMap.compAlternatingMap_apply, hv1, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, zero_mul, pow_zero,
          one_smul]
    rw [hodgeStar_top B hB vol hlk, smul_smul, volumeDiscriminant_mul_vol_hodgeStar_one B hB vol,
      one_smul]
  | succ k ih =>
    have hkl1 : k + (l + 1) = Module.finrank R M := by omega
    have hl1k : l + 1 + k = Module.finrank R M := by omega
    let L : ⋀[R]^(k + 1) M →ₗ[R] ⋀[R]^(k + 1) M := volumeDiscriminant B vol •
      (hodgeStar B hB vol hlk).toLinearMap.comp (hodgeStar B hB vol hkl).toLinearMap
    let Rmap : ⋀[R]^(k + 1) M →ₗ[R] ⋀[R]^(k + 1) M := (-1 : R) ^ ((k + 1) * l) • LinearMap.id
    change L x = Rmap x; suffices hLR : L = Rmap by rw [hLR]
    refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp only [L, Rmap, LinearMap.compAlternatingMap_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
    rw [show ιMulti R (k + 1) v =
        TauCeti.ExteriorAlgebra.wedgeLeft (v 0) k (ιMulti R k (Matrix.vecTail v)) by
      rw [TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
      congr 1; ext i; cases i using Fin.cases <;> simp [Matrix.vecTail]]
    exact volumeDiscriminant_smul_hodgeStar_hodgeStar_wedgeLeft hB hBsymm vol hkl hlk hkl1 hl1k
      (v 0) (ιMulti R k (Matrix.vecTail v)) (ih hkl1 hl1k (ιMulti R k (Matrix.vecTail v)))

private theorem volumeDiscriminant_mul_wedgePairing_hodgeStar {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = Module.finrank R M) (x y : ⋀[R]^k M) :
    volumeDiscriminant B vol * wedgePairing vol hkl x (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y := by
  rw [volumeDiscriminant_def, ← B.discr_def vol, ← exteriorPower_hodgeStar_apply B hB vol hkl x]
  exact discr_mul_exteriorPower_hodgeStar_hodgeStar B hB vol hkl x y

/-- **Discriminant scaled isometry on exterior powers**:
`volumeDiscriminant B vol * B.exteriorPower l (⋆_{k, l}(x)) (⋆_{k, l}(y)) = B.exteriorPower k x y`.
-/
theorem volumeDiscriminant_mul_exteriorPower_hodgeStar {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (_hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = Module.finrank R M) (x y : ⋀[R]^k M) :
    volumeDiscriminant B vol *
      B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y := by
  rw [volumeDiscriminant_def, ← B.discr_def vol]
  exact discr_mul_exteriorPower_hodgeStar_hodgeStar B hB vol hkl x y

/-- **Complementary wedge formula** in `ExteriorAlgebra R M`:
`volumeDiscriminant B vol • (x * ⋆_{k, l}(y)) = B.exteriorPower k x y • vol.symm 1`. -/
theorem volumeDiscriminant_smul_coe_mul_hodgeStar {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (_hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = Module.finrank R M) (x y : ⋀[R]^k M) :
    volumeDiscriminant B vol •
        ((x : ExteriorAlgebra R M) * (hodgeStar B hB vol hkl y : ExteriorAlgebra R M)) =
      B.exteriorPower k x y • (vol.symm 1 : ExteriorAlgebra R M) := by
  let z : ⋀[R]^(Module.finrank R M) M :=
    ⟨(x : ExteriorAlgebra R M) * (hodgeStar B hB vol hkl y : ExteriorAlgebra R M),
      hkl ▸ SetLike.mul_mem_graded x.property (hodgeStar B hB vol hkl y).property⟩
  have hz : z = wedgePairing vol hkl x (hodgeStar B hB vol hkl y) • vol.symm 1 := by
    rw [wedgePairing_apply_eq_of_coe_mul_eq vol hkl x _ z rfl]; exact eq_vol_smul_symm_one vol z
  have hval := congrArg (fun u : ⋀[R]^(Module.finrank R M) M ↦
    volumeDiscriminant B vol • (u : ExteriorAlgebra R M)) hz
  simp only [z, SetLike.val_smul, smul_smul] at hval
  rwa [volumeDiscriminant_mul_wedgePairing_hodgeStar hB vol hkl x y] at hval

/-- Typed `exteriorPower.wedge` form of the complementary wedge formula. -/
theorem volumeDiscriminant_smul_wedge_hodgeStar {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = Module.finrank R M) (x y : ⋀[R]^k M) :
    volumeDiscriminant B vol • wedge R M k l x (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y • (hkl ▸ vol).symm 1 := by
  have hcoe : ∀ {a b : ℕ} (hab : a = b) (e : ⋀[R]^b M ≃ₗ[R] R),
      (((hab ▸ e).symm 1 : ⋀[R]^a M) : ExteriorAlgebra R M) =
        (e.symm 1 : ExteriorAlgebra R M) := by rintro a b rfl _; rfl
  apply Subtype.ext
  simpa only [SetLike.val_smul, coe_wedge, hcoe hkl vol] using
    volumeDiscriminant_smul_coe_mul_hodgeStar hB hBsymm vol hkl x y

/-- **Unit-discriminant double Hodge star law** (`volumeDiscriminant B vol = 1`). -/
theorem hodgeStar_hodgeStar_of_volumeDiscriminant_eq_one {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hΔ : volumeDiscriminant B vol = 1) {k l : ℕ} (hkl : k + l = Module.finrank R M)
    (hlk : l + k = Module.finrank R M) (x : ⋀[R]^k M) :
    hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x := by
  simpa [hΔ] using volumeDiscriminant_smul_hodgeStar_hodgeStar hB hBsymm vol hkl hlk x

/-- **Unit-discriminant Hodge star isometry** (`volumeDiscriminant B vol = 1`). -/
theorem exteriorPower_hodgeStar_of_volumeDiscriminant_eq_one {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hΔ : volumeDiscriminant B vol = 1) {k l : ℕ} (hkl : k + l = Module.finrank R M)
    (x y : ⋀[R]^k M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y := by
  simpa [hΔ] using volumeDiscriminant_mul_exteriorPower_hodgeStar hB hBsymm vol hkl x y

/-- **Unit-discriminant complementary wedge formula** (`volumeDiscriminant B vol = 1`). -/
theorem coe_mul_hodgeStar_of_volumeDiscriminant_eq_one {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hΔ : volumeDiscriminant B vol = 1) {k l : ℕ} (hkl : k + l = Module.finrank R M)
    (x y : ⋀[R]^k M) :
    (x : ExteriorAlgebra R M) * (hodgeStar B hB vol hkl y : ExteriorAlgebra R M) =
      B.exteriorPower k x y • (vol.symm 1 : ExteriorAlgebra R M) := by
  simpa [hΔ] using volumeDiscriminant_smul_coe_mul_hodgeStar hB hBsymm vol hkl x y

/-- **Adjoint contraction via the Hodge star** in `⋀[R]^k M`: for `u : M`,
`hk1l : k + 1 + l = Module.finrank R M`, `hl1k : l + 1 + k = Module.finrank R M`, and
`z : ⋀[R]^(k + 1) M`, `koszulDifferential (B u) k z = (-1)^(finrank R M * k) •
volumeDiscriminant B vol • ⋆_{l+1, k}(u ∧ ⋆_{k+1, l}(z))`. -/
theorem koszulDifferential_eq_volumeDiscriminant_smul {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (u : M) {k l : ℕ} (hk1l : k + 1 + l = Module.finrank R M)
    (hl1k : l + 1 + k = Module.finrank R M) (z : ⋀[R]^(k + 1) M) :
    TauCeti.koszulDifferential (B u) k z =
      (-1 : R) ^ (Module.finrank R M * k) •
        (volumeDiscriminant B vol •
          hodgeStar B hB vol hl1k
            (TauCeti.ExteriorAlgebra.wedgeLeft u l (hodgeStar B hB vol hk1l z))) := by
  have hlk1 : l + (k + 1) = Module.finrank R M := by omega
  have hinter := koszulDifferential_hodgeStar hB hBsymm vol u hl1k hlk1
    (hodgeStar B hB vol hk1l z)
  have hsmul := congrArg (fun x ↦ (TauCeti.koszulDifferential (B u) k) x)
    (volumeDiscriminant_smul_hodgeStar_hodgeStar hB hBsymm vol hk1l hlk1 z)
  rw [map_smul, map_smul, hinter, smul_comm (volumeDiscriminant B vol)] at hsmul
  have hmul := congrArg (fun w ↦ (-1 : R) ^ ((k + 1) * l) • w) hsmul.symm
  rw [smul_smul, neg_one_pow_mul_self (R := R), one_smul, smul_smul, ← pow_add] at hmul
  have hparity : (-1 : R) ^ ((k + 1) * l + l) = (-1 : R) ^ (Module.finrank R M * k) := by
    rw [← hk1l, show (k + 1) * l + l = k * l + 2 * l by ring,
      show (k + 1 + l) * k = k * l + k * (k + 1) by ring,
      pow_add, pow_add, (even_two_mul l).neg_one_pow, (Nat.even_mul_succ_self k).neg_one_pow]
  rwa [hparity] at hmul

/-- Coerced `ExteriorAlgebra R M` form of adjoint contraction via the Hodge star. -/
theorem contractLeft_eq_volumeDiscriminant_smul {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (u : M) {k l : ℕ} (hk1l : k + 1 + l = Module.finrank R M)
    (hl1k : l + 1 + k = Module.finrank R M) (z : ⋀[R]^(k + 1) M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u) (z : ExteriorAlgebra R M) =
      (-1 : R) ^ (Module.finrank R M * k) •
        (volumeDiscriminant B vol •
          (hodgeStar B hB vol hl1k
            (TauCeti.ExteriorAlgebra.wedgeLeft u l (hodgeStar B hB vol hk1l z)) :
            ExteriorAlgebra R M)) := by
  simpa only [TauCeti.coe_koszulDifferential_apply, SetLike.val_smul] using
    congrArg Subtype.val
      (koszulDifferential_eq_volumeDiscriminant_smul hB hBsymm vol u hk1l hl1k z)

/-- Inverse-discriminant form of adjoint contraction in `⋀[R]^k M`:
`(isUnit_volumeDiscriminant B hB vol).unit⁻¹ • koszulDifferential (B u) k z =
(-1)^(finrank R M * k) • ⋆_{l+1, k}(u ∧ ⋆_{k+1, l}(z))`. -/
theorem inv_unit_volumeDiscriminant_smul_koszulDifferential_eq {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (u : M) {k l : ℕ} (hk1l : k + 1 + l = Module.finrank R M)
    (hl1k : l + 1 + k = Module.finrank R M) (z : ⋀[R]^(k + 1) M) :
    (isUnit_volumeDiscriminant B hB vol).unit⁻¹ • TauCeti.koszulDifferential (B u) k z =
      (-1 : R) ^ (Module.finrank R M * k) •
        hodgeStar B hB vol hl1k
          (TauCeti.ExteriorAlgebra.wedgeLeft u l (hodgeStar B hB vol hk1l z)) := by
  rw [koszulDifferential_eq_volumeDiscriminant_smul hB hBsymm vol u hk1l hl1k z,
    smul_comm ((-1 : R) ^ (Module.finrank R M * k)) (volumeDiscriminant B vol),
    Units.smul_def, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- Inverse-discriminant form of adjoint contraction in `ExteriorAlgebra R M`. -/
theorem inv_unit_volumeDiscriminant_smul_contractLeft_eq {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (u : M) {k l : ℕ} (hk1l : k + 1 + l = Module.finrank R M)
    (hl1k : l + 1 + k = Module.finrank R M) (z : ⋀[R]^(k + 1) M) :
    (isUnit_volumeDiscriminant B hB vol).unit⁻¹ •
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u)
          (z : ExteriorAlgebra R M) =
      (-1 : R) ^ (Module.finrank R M * k) •
        (hodgeStar B hB vol hl1k
          (TauCeti.ExteriorAlgebra.wedgeLeft u l (hodgeStar B hB vol hk1l z)) :
          ExteriorAlgebra R M) := by
  simpa only [TauCeti.coe_koszulDifferential_apply, Units.smul_def, SetLike.val_smul] using
    congrArg Subtype.val
      (inv_unit_volumeDiscriminant_smul_koszulDifferential_eq hB hBsymm vol u hk1l hl1k z)

end HodgeStarGeneral

end exteriorPower
