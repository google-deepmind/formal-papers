module

public import PaperLib.Algebra.MonoidalHomHopf.Coalgebra

/-!
# Monoidal Hom-Bialgebras and Monoidal Hom-Hopf Algebras

Monoidal Hom-bialgebras, the augmentation projection `bar`, and monoidal Hom-Hopf algebras over a
commutative ring `R`, following Caenepeel–Goyvaerts ("Monoidal Hom-Hopf algebras", 2011).

## Main declarations

- `MonoidalHom.MonoidalHomBialgebra`, `MonoidalHom.comul_hmul`, `MonoidalHom.counit_hmul_apply`,
  `MonoidalHom.bar`, `MonoidalHom.barLinearMap`, `MonoidalHom.isHomMap_barLinearMap`,
  `MonoidalHom.instMonoidalHomBialgebraBase`.
- `MonoidalHom.MonoidalHomHopfAlgebra`, `MonoidalHom.antipode`, `MonoidalHom.isHomMap_antipode`,
  `MonoidalHom.antipode_one`, `MonoidalHom.counit_antipode`, `MonoidalHom.antipode_hmul`,
  `MonoidalHom.comul_antipode`, `MonoidalHom.instMonoidalHomHopfAlgebraBase`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Monoidal Hom-bialgebras and augmentation projection -/

/-- A monoidal Hom-bialgebra over `R` is simultaneously a monoidal Hom-algebra and a monoidal
Hom-coalgebra where `comul` and `counit` preserve Hom-multiplication and the Hom-unit. -/
class MonoidalHomBialgebra (R : Type*) [CommRing R] (H : Type*) [AddCommGroup H] [Module R H]
    extends MonoidalHomAlgebra R H, MonoidalHomCoalgebra R H where
  /-- `comul` preserves Hom-multiplication (into `H ⊗[R] H`). -/
  comul_hmul : ∀ a b : H, comul (hmul R a b) = hmul R (comul a) (comul b)
  /-- `comul` preserves the Hom-unit. -/
  comul_one : comul (MonoidalHomAlgebra.one (R := R)) =
    MonoidalHomAlgebra.one (R := R) ⊗ₜ[R] MonoidalHomAlgebra.one (R := R)
  /-- `counit` preserves Hom-multiplication. -/
  counit_hmul : ∀ a b : H, counit (hmul R a b) = counit a * counit b
  /-- `counit` preserves the Hom-unit. -/
  counit_one : counit (MonoidalHomAlgebra.one (R := R)) = 1

attribute [simp] MonoidalHomBialgebra.comul_one MonoidalHomBialgebra.counit_hmul
  MonoidalHomBialgebra.counit_one

section MonoidalHomBialgebraBasic

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]

@[simp]
theorem comul_hmul (a b : H) :
    comul (R := R) (hmul R a b) = hmul R (comul (R := R) a) (comul (R := R) b) :=
  MonoidalHomBialgebra.comul_hmul a b

@[simp]
theorem counit_hmul_apply (a b : H) :
    counit (R := R) (hmul R a b) = counit (R := R) a * counit (R := R) b :=
  MonoidalHomBialgebra.counit_hmul a b

@[simp]
theorem counit_one_apply : counit (R := R) (one (R := R) (A := H)) = 1 :=
  MonoidalHomBialgebra.counit_one

@[simp]
theorem comul_one_apply :
    comul (R := R) (one (R := R) (A := H)) =
      one (R := R) (A := H) ⊗ₜ[R] one (R := R) (A := H) :=
  MonoidalHomBialgebra.comul_one

end MonoidalHomBialgebraBasic

section MonoidalHomBialgebraBar

/-- The augmentation projection `bar R h = h - counit h • one` into `ker counit`. -/
def bar (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] (h : H) : H :=
  h - counit (R := R) h • one (R := R)

/-- The `R`-linear augmentation projection `barLinearMap R : H →ₗ[R] H`. -/
def barLinearMap (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomBialgebra R H] : H →ₗ[R] H where
  toFun := bar R
  map_add' a b := by
    simp only [bar, map_add, add_smul]
    abel
  map_smul' r h := by
    simp only [bar, map_smul, smul_eq_mul, smul_sub, smul_smul, RingHom.id_apply]

section Lemmas

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomBialgebra R H]

theorem bar_def (h : H) : bar R h = h - counit (R := R) h • one (R := R) := rfl

@[simp]
theorem bar_zero : bar R (0 : H) = 0 := by simp [bar_def]

@[simp]
theorem bar_add (a b : H) : bar R (a + b) = bar R a + bar R b :=
  map_add (barLinearMap R H) a b

@[simp]
theorem bar_smul (r : R) (h : H) : bar R (r • h) = r • bar R h :=
  map_smul (barLinearMap R H) r h

@[simp]
theorem bar_one : bar R (one (R := R) (A := H)) = 0 := by
  simp [bar_def]

@[simp]
theorem counit_bar (h : H) : counit (R := R) (bar R h) = 0 := by
  simp [bar_def]

theorem bar_mem_kerCounit (h : H) : bar R h ∈ LinearMap.ker (counit (R := R) (C := H)) := by
  simp [LinearMap.mem_ker]

@[simp]
theorem bar_twist (h : H) : bar R (twist (R := R) h) = twist (R := R) (bar R h) := by
  simp [bar_def]

@[simp]
theorem bar_twistInv (h : H) : bar R (twistInv (R := R) h) = twistInv (R := R) (bar R h) := by
  simp [bar_def]

theorem bar_eq_self_of_counit_eq_zero {h : H} (hh : counit (R := R) h = 0) : bar R h = h := by
  simp [bar_def, hh]

@[simp]
theorem barLinearMap_apply (h : H) : barLinearMap R H h = bar R h := rfl

theorem isHomMap_barLinearMap : IsHomMap (barLinearMap R H) :=
  (isHomMap_iff _).mpr fun _ ↦ by simp

end Lemmas

end MonoidalHomBialgebraBar

section MonoidalHomBialgebraBase

variable {R : Type*} [CommRing R]

/-- The base ring `R` as a monoidal Hom-bialgebra. -/
instance instMonoidalHomBialgebraBase : MonoidalHomBialgebra R R where
  comul_hmul a b := by simp
  comul_one := rfl
  counit_hmul a b := by simp
  counit_one := rfl

end MonoidalHomBialgebraBase

/-! ### 2. Monoidal Hom-Hopf algebras and antipode properties -/

/-- A monoidal Hom-Hopf algebra over `R` is a monoidal Hom-bialgebra `(H, α)` equipped with an
`R`-linear antipode `antipode : H →ₗ[R] H` commuting with `twist` and providing the two-sided
convolution inverse to `id`. -/
class MonoidalHomHopfAlgebra (R : Type*) [CommRing R] (H : Type*) [AddCommGroup H] [Module R H]
    extends MonoidalHomBialgebra R H where
  /-- The antipode map `S : H →ₗ[R] H`. -/
  antipode : H →ₗ[R] H
  /-- Compatibility of `antipode` with `twist`. -/
  antipode_twist :
    antipode.comp (HomModule.twist (R := R) (M := H)).toLinearMap =
      (HomModule.twist (R := R) (M := H)).toLinearMap.comp antipode
  /-- Left antipode axiom: `S(h₁) h₂ = ε(h) 1`. -/
  mul_antipode_comul :
    (MonoidalHomAlgebra.mul (R := R)).comp
        ((TensorProduct.map antipode (LinearMap.id (R := R) (M := H))).comp
          (MonoidalHomCoalgebra.comul (R := R))) =
      (LinearMap.toSpanSingleton R H (MonoidalHomAlgebra.one (R := R))).comp
        (MonoidalHomCoalgebra.counit (R := R))
  /-- Right antipode axiom: `h₁ S(h₂) = ε(h) 1`. -/
  mul_comul_antipode :
    (MonoidalHomAlgebra.mul (R := R)).comp
        ((TensorProduct.map (LinearMap.id (R := R) (M := H)) antipode).comp
          (MonoidalHomCoalgebra.comul (R := R))) =
      (LinearMap.toSpanSingleton R H (MonoidalHomAlgebra.one (R := R))).comp
        (MonoidalHomCoalgebra.counit (R := R))

export MonoidalHomHopfAlgebra (antipode)

section MonoidalHomHopfAlgebraBasic

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

/-- The antipode is a Hom-linear map. -/
theorem isHomMap_antipode : IsHomMap (antipode (R := R) (H := H)) :=
  MonoidalHomHopfAlgebra.antipode_twist

@[simp]
theorem antipode_twist_apply (h : H) :
    antipode (R := R) (twist (R := R) h) = twist (R := R) (antipode (R := R) h) :=
  (isHomMap_antipode (R := R) (H := H)).map_twist h

@[simp]
theorem antipode_twistInv_apply (h : H) :
    antipode (R := R) (twistInv (R := R) h) = twistInv (R := R) (antipode (R := R) h) :=
  (isHomMap_antipode (R := R) (H := H)).map_twistInv h

theorem convMul_antipode_id :
    convMul R (antipode (R := R) (H := H)) LinearMap.id = convOne R H H :=
  MonoidalHomHopfAlgebra.mul_antipode_comul (R := R)

theorem convMul_id_antipode :
    convMul R LinearMap.id (antipode (R := R) (H := H)) = convOne R H H :=
  MonoidalHomHopfAlgebra.mul_comul_antipode (R := R)

@[simp]
theorem antipode_one : antipode (R := R) (one (R := R) (A := H)) = one (R := R) := by
  have h := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) (one (R := R) (A := H))
  simp only [convMul_apply, convOne_apply, comul_one_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, ← hmul_def, hmul_one, counit_one_apply, one_smul] at h
  exact (twist (R := R) (M := H)).injective (by simpa using h)

@[simp]
theorem counit_antipode (h : H) : counit (R := R) (antipode (R := R) h) = counit (R := R) h := by
  have h1 := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) h
  have h2 := congrArg (counit (R := R)) h1
  have hr := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := H)) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hr
  have h_lhs : counit (R := R) (convMul R (antipode (R := R) (H := H)) LinearMap.id h) =
      counit (R := R) (antipode (R := R) (twistInv (R := R) h)) := by
    rw [convMul_apply]
    have h_eq :
        counit (R := R) ((mul (R := R))
          ((TensorProduct.map (antipode (R := R)) (LinearMap.id (R := R) (M := H)))
            (comul (R := R) h))) =
        counit (R := R) (antipode (R := R)
          ((TensorProduct.rid R H)
            ((TensorProduct.map (LinearMap.id (R := R) (M := H)) (counit (R := R)))
              (comul (R := R) h)))) := by
      generalize comul (R := R) h = ch
      induction ch using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, ← hmul_def, counit_hmul_apply,
          TensorProduct.rid_tmul, map_smul, smul_eq_mul, mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [h_eq, hr]
  rw [h_lhs] at h2
  simpa only [convOne_apply, map_smul, counit_one_apply, smul_eq_mul, mul_one,
    antipode_twistInv_apply, counit_twistInv_apply] using h2

/-- Anti-multiplicativity of the antipode: `S(ab) = S(b)S(a)`. -/
theorem antipode_hmul (a b : H) :
    antipode (R := R) (hmul R a b) = hmul R (antipode (R := R) b) (antipode (R := R) a) := by
  let μ : H ⊗[R] H →ₗ[R] H := mul (R := R)
  let L : H ⊗[R] H →ₗ[R] H := (antipode (R := R)).comp μ
  let K : H ⊗[R] H →ₗ[R] H := μ.comp
    ((TensorProduct.map (antipode (R := R)) (antipode (R := R))).comp
      (TensorProduct.comm R H H).toLinearMap)
  have hμ : IsHomMap μ := isHomMap_mul
  have hL : IsHomMap L := (isHomMap_antipode (R := R) (H := H)).comp hμ
  have hK : IsHomMap K := by
    rw [isHomMap_iff]
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [K, μ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, twist_tmul, ← hmul_def, antipode_twist_apply, hmul_twist]
    | add x y hx hy => simp [map_add, hx, hy]
  have h_left : convMul R L μ = convOne R (H ⊗[R] H) H := by
    apply TensorProduct.ext'
    intro x y
    have hx := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) (hmul R x y)
    simp only [convMul_apply, convOne_apply, counit_hmul_apply] at hx
    change μ ((TensorProduct.map L μ) ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
        (comul (R := R) x ⊗ₜ[R] comul (R := R) y))) =
      (counit (R := R) x * counit (R := R) y) • one (R := R)
    have h_eq : (TensorProduct.map ((antipode (R := R)).comp μ) μ)
        ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
          (comul (R := R) x ⊗ₜ[R] comul (R := R) y)) =
        (TensorProduct.map (antipode (R := R)) (LinearMap.id (R := R) (M := H)))
          (comul (R := R) (hmul R x y)) := by
      rw [comul_hmul]
      change _ = (TensorProduct.map (antipode (R := R)) (LinearMap.id (R := R) (M := H)))
        ((TensorProduct.map μ μ) ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
          (comul (R := R) x ⊗ₜ[R] comul (R := R) y)))
      generalize comul (R := R) x = cx
      generalize comul (R := R) y = cy
      induction cx using TensorProduct.inductionOn with
      | tmul x₁ x₂ =>
        induction cy using TensorProduct.inductionOn with
        | tmul y₁ y₂ => rfl
        | add b₁ b₂ hb₁ hb₂ =>
          simp only [TensorProduct.tmul_add, map_add] at hb₁ hb₂ ⊢
          rw [hb₁, hb₂]
      | add a₁ a₂ ha₁ ha₂ =>
        simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢
        rw [ha₁, ha₂]
    change μ ((TensorProduct.map ((antipode (R := R)).comp μ) μ) _) = _
    rw [h_eq]
    exact hx
  have h_right : convMul R μ K = convOne R (H ⊗[R] H) H := by
    apply TensorProduct.ext'
    intro x y
    change μ ((TensorProduct.map μ K) ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
        (comul (R := R) x ⊗ₜ[R] comul (R := R) y))) =
      (counit (R := R) x * counit (R := R) y) • one (R := R)
    have h_inner : ∀ (u w : H),
        μ ((TensorProduct.map μ K) ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
          ((u ⊗ₜ[R] w) ⊗ₜ[R] comul (R := R) y))) =
        counit (R := R) y • twist (R := R) (hmul R u (antipode (R := R) w)) := by
      intro u w
      have hy := DFunLike.congr_fun (convMul_id_antipode (R := R) (H := H)) y
      simp only [convMul_apply, convOne_apply] at hy
      have h_step : ∀ (cy : H ⊗[R] H),
          μ ((TensorProduct.map μ K) ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
            ((u ⊗ₜ[R] w) ⊗ₜ[R] cy))) =
          hmul R (twist (R := R) u)
            (hmul R (twistInv (R := R) (μ ((TensorProduct.map (LinearMap.id (R := R) (M := H))
              (antipode (R := R))) cy))) (antipode (R := R) w)) := by
        intro cy
        induction cy using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.coe_toLinearMap,
            TensorProduct.map_tmul, K, μ, LinearMap.comp_apply, TensorProduct.comm_tmul,
            LinearMap.id_apply, ← hmul_def]
          calc
            hmul R (hmul R u y₁) (hmul R (antipode (R := R) y₂) (antipode (R := R) w))
                = hmul R (twist (R := R) u)
                    (hmul R y₁ (twistInv (R := R)
                      (hmul R (antipode (R := R) y₂) (antipode (R := R) w)))) :=
                  hom_assoc_left u y₁ _
            _ = hmul R (twist (R := R) u)
                    (hmul R y₁ (hmul R (twistInv (R := R) (antipode (R := R) y₂))
                      (twistInv (R := R) (antipode (R := R) w)))) := by
                  rw [hmul_twistInv]
            _ = hmul R (twist (R := R) u)
                    (hmul R (hmul R (twistInv (R := R) y₁)
                        (twistInv (R := R) (antipode (R := R) y₂)))
                      (twist (R := R) (twistInv (R := R) (antipode (R := R) w)))) := by
                  congr 1
                  exact hom_assoc_right y₁ (twistInv (R := R) (antipode (R := R) y₂))
                    (twistInv (R := R) (antipode (R := R) w))
            _ = hmul R (twist (R := R) u)
                    (hmul R (twistInv (R := R) (hmul R y₁ (antipode (R := R) y₂)))
                      (antipode (R := R) w)) := by
                  rw [hmul_twistInv, twist_twistInv]
        | add a₁ a₂ ha₁ ha₂ =>
          simp only [TensorProduct.tmul_add, map_add, ha₁, ha₂, hmul_add, add_hmul]
      rw [h_step (comul (R := R) y), hy]
      simp [hmul_twist]
    have h_outer : ∀ (cx : H ⊗[R] H),
        μ ((TensorProduct.map μ K) ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
          (cx ⊗ₜ[R] comul (R := R) y))) =
        counit (R := R) y • twist (R := R)
          (μ ((TensorProduct.map (LinearMap.id (R := R) (M := H)) (antipode (R := R))) cx)) := by
      intro cx
      induction cx using TensorProduct.inductionOn with
      | tmul u w => simpa [μ, ← hmul_def] using h_inner u w
      | add a₁ a₂ ha₁ ha₂ => simp only [TensorProduct.add_tmul, map_add, smul_add, ha₁, ha₂]
    have hx := DFunLike.congr_fun (convMul_id_antipode (R := R) (H := H)) x
    simp only [convMul_apply, convOne_apply] at hx
    rw [h_outer (comul (R := R) x), hx]
    simp [smul_smul, mul_comm]
  exact DFunLike.congr_fun (eq_of_convMul_eq_convOne hL hK h_left h_right) (a ⊗ₜ[R] b)

end MonoidalHomHopfAlgebraBasic

private noncomputable def comulUntwist {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H →ₗ[R] H ⊗[R] H :=
  (TensorProduct.map (twist (R := R) (M := H)).toLinearMap
    (twist (R := R) (M := H)).toLinearMap).comp (comul (R := R))

private lemma comulUntwist_coassoc {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] :
    (TensorProduct.map (LinearMap.id (R := R) (M := H)) (comulUntwist (R := R) (H := H))).comp
        (comulUntwist (R := R) (H := H)) =
      (TensorProduct.assoc R H H H).toLinearMap.comp
        ((TensorProduct.map (comulUntwist (R := R) (H := H)) (LinearMap.id (R := R) (M := H))).comp
          (comulUntwist (R := R) (H := H))) := by
  ext y
  have hy := DFunLike.congr_fun (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := H)) y
  have h_tw := congrArg (TensorProduct.map
      ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)
      (TensorProduct.map
        ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)
        ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap))) hy
  have h_lhs :
      (TensorProduct.map
          ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)
          (TensorProduct.map
            ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)
            ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)))
        ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R)))
          (comul (R := R) y)) =
        (TensorProduct.map (LinearMap.id (R := R) (M := H)) (comulUntwist (R := R) (H := H))).comp
          (comulUntwist (R := R) (H := H)) y := by
    simp only [LinearMap.comp_apply, comulUntwist]
    generalize comul (R := R) y = cy
    induction cy using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        twist_twistInv, LinearMap.id_apply]
      have hcy₂ := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H)) y₂
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcy₂
      rw [hcy₂]
      generalize comul (R := R) y₂ = cy₂
      induction cy₂ using TensorProduct.inductionOn with
      | tmul a b => simp
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
        rw [hu, hv]
    | add u v hu hv =>
      simp only [map_add] at hu hv ⊢
      rw [hu, hv]
  have h_rhs :
      (TensorProduct.map
          ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)
          (TensorProduct.map
            ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)
            ((twist (R := R) (M := H)).toLinearMap.comp (twist (R := R) (M := H)).toLinearMap)))
        ((TensorProduct.assoc R H H H).toLinearMap
          ((TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := H)).toLinearMap)
            (comul (R := R) y))) =
        (TensorProduct.assoc R H H H).toLinearMap
          ((TensorProduct.map (comulUntwist (R := R) (H := H))
            (LinearMap.id (R := R) (M := H))).comp (comulUntwist (R := R) (H := H)) y) := by
    simp only [LinearMap.comp_apply, comulUntwist]
    generalize comul (R := R) y = cy
    induction cy using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply]
      have hcy₁ := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H)) y₁
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcy₁
      rw [hcy₁]
      generalize comul (R := R) y₁ = cy₁
      induction cy₁ using TensorProduct.inductionOn with
      | tmul a b => simp
      | add u v hu hv =>
        simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
        rw [hu, hv]
    | add u v hu hv =>
      simp only [map_add] at hu hv ⊢
      rw [hu, hv]
  simp only [LinearMap.comp_apply] at hy h_tw ⊢
  rw [h_lhs, h_rhs] at h_tw
  exact h_tw

private lemma comulUntwist_counit_left {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] (y : H) :
    (TensorProduct.lid R H)
        ((TensorProduct.map (counit (R := R)) (LinearMap.id (R := R) (M := H)))
          (comulUntwist (R := R) (H := H) y)) = y := by
  have hy := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := H)) y
  have h_tw := congrArg (twist (R := R) (M := H)) hy
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twist_twistInv] at h_tw
  have h_eq : (TensorProduct.lid R H)
      ((TensorProduct.map (counit (R := R)) (LinearMap.id (R := R) (M := H)))
        (comulUntwist (R := R) (H := H) y)) =
      twist (R := R) ((TensorProduct.lid R H)
        ((TensorProduct.map (counit (R := R)) (LinearMap.id (R := R) (M := H)))
          (comul (R := R) y))) := by
    simp only [comulUntwist, LinearMap.comp_apply]
    generalize comul (R := R) y = cy
    induction cy using TensorProduct.inductionOn with
    | tmul y₁ y₂ => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [h_eq, h_tw]

section MonoidalHomHopfAlgebraAntipodeComul

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]

/-- Anti-comultiplicativity of the antipode: `Δ(S(h)) = S(h₂) ⊗ S(h₁)`. -/
theorem comul_antipode (h : H) :
    comul (R := R) (antipode (R := R) h) =
      (TensorProduct.map (antipode (R := R)) (antipode (R := R))).comp
        (TensorProduct.comm R H H).toLinearMap (comul (R := R) h) := by
  let δ : H →ₗ[R] H ⊗[R] H := comul (R := R)
  let L : H →ₗ[R] H ⊗[R] H := δ.comp (antipode (R := R))
  let K : H →ₗ[R] H ⊗[R] H :=
    (TensorProduct.map (antipode (R := R)) (antipode (R := R))).comp
      ((TensorProduct.comm R H H).toLinearMap.comp δ)
  have hδ : IsHomMap δ := isHomMap_comul
  have hL : IsHomMap L := hδ.comp (isHomMap_antipode (R := R) (H := H))
  have hK : IsHomMap K := by
    rw [isHomMap_iff]
    intro x
    have hx := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H)) x
    simp only [K, δ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx ⊢
    rw [hx]
    clear hx
    generalize comul (R := R) x = cx
    induction cx using TensorProduct.inductionOn with
    | tmul x₁ x₂ => simp [antipode_twist_apply]
    | add a b ha hb => simp [map_add, ha, hb]
  have h_left : convMul R L δ = convOne R H (H ⊗[R] H) := by
    ext x
    have hx := DFunLike.congr_fun (convMul_antipode_id (R := R) (H := H)) x
    simp only [convMul_apply, convOne_apply] at hx
    have h_eq :
        (mul (R := R) (A := H ⊗[R] H))
          ((TensorProduct.map (δ.comp (antipode (R := R))) δ) (comul (R := R) x)) =
        comul (R := R) ((mul (R := R) (A := H))
          ((TensorProduct.map (antipode (R := R)) (LinearMap.id (R := R) (M := H)))
            (comul (R := R) x))) := by
      generalize comul (R := R) x = cx
      induction cx using TensorProduct.inductionOn with
      | tmul x₁ x₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, δ,
          ← hmul_def, comul_hmul]
      | add a b ha hb => simp only [map_add, ha, hb]
    change (mul (R := R) (A := H ⊗[R] H))
        ((TensorProduct.map (δ.comp (antipode (R := R))) δ) (comul (R := R) x)) =
      counit (R := R) x • (one (R := R) (A := H) ⊗ₜ[R] one (R := R) (A := H))
    rw [h_eq, hx, map_smul, comul_one_apply]
  have h_right : convMul R δ K = convOne R H (H ⊗[R] H) := by
    ext x
    let comul0 : H →ₗ[R] H ⊗[R] H := comulUntwist (R := R) (H := H)
    let twistInv2 : H →ₗ[R] H :=
      (twistInv (R := R) (M := H)).toLinearMap.comp (twistInv (R := R) (M := H)).toLinearMap
    let twistInv2T : H ⊗[R] H →ₗ[R] H ⊗[R] H := TensorProduct.map twistInv2 twistInv2
    have h_comul_comul :
        (TensorProduct.map (comul (R := R)) (comul (R := R))).comp (comul (R := R)) =
          (TensorProduct.map twistInv2T twistInv2T).comp
            ((TensorProduct.map comul0 comul0).comp comul0) := by
      ext y
      simp only [LinearMap.comp_apply, twistInv2T, twistInv2, comul0, comulUntwist]
      generalize comul (R := R) y = cy
      induction cy using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have ht₁ := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H)) y₁
        have ht₂ := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := H)) y₂
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at ht₁ ht₂
        rw [ht₁, ht₂]
        clear ht₁ ht₂
        generalize comul (R := R) y₁ = cy₁
        generalize comul (R := R) y₂ = cy₂
        induction cy₁ using TensorProduct.inductionOn with
        | tmul a₁ a₂ =>
          induction cy₂ using TensorProduct.inductionOn with
          | tmul b₁ b₂ => simp
          | add u v hu hv =>
            simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
            rw [hu, hv]
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
          rw [hu, hv]
      | add u v hu hv =>
        simp only [map_add] at hu hv ⊢
        rw [hu, hv]
    let Φ : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
      (TensorProduct.map (mul (R := R)) (mul (R := R))).comp
        ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap.comp
          (TensorProduct.map (LinearMap.id (R := R) (M := H ⊗[R] H))
            ((TensorProduct.map (antipode (R := R)) (antipode (R := R))).comp
              (TensorProduct.comm R H H).toLinearMap)))
    have h_conv_eq : convMul R δ K x =
        Φ ((TensorProduct.map (comul (R := R)) (comul (R := R))).comp (comul (R := R)) x) := by
      rw [convMul_apply]
      change (mul (R := R) (A := H ⊗[R] H)) ((TensorProduct.map δ K) (comul (R := R) x)) =
        Φ ((TensorProduct.map (comul (R := R)) (comul (R := R))) (comul (R := R) x))
      generalize comul (R := R) x = cx
      induction cx using TensorProduct.inductionOn with
      | tmul x₁ x₂ => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    have h_phi_tw :
        Φ.comp (TensorProduct.map twistInv2T twistInv2T) = twistInv2T.comp Φ := by
      apply TensorProduct.ext'
      intro ab cd
      induction ab using TensorProduct.inductionOn with
      | tmul a b =>
        induction cd using TensorProduct.inductionOn with
        | tmul c d =>
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, twistInv2T, twistInv2,
            Φ, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, LinearMap.id_apply,
            TensorProduct.tensorTensorTensorComm_tmul, ← hmul_def, antipode_twistInv_apply,
            hmul_twistInv]
        | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
          rw [hu, hv]
      | add u v hu hv =>
        simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
        rw [hu, hv]
    have h_antipode0 : ∀ y : H,
        (mul (R := R)).comp
            ((TensorProduct.map (LinearMap.id (R := R) (M := H)) (antipode (R := R))).comp
              comul0) y =
          counit (R := R) y • one (R := R) := by
      intro y
      have hy := DFunLike.congr_fun (convMul_id_antipode (R := R) (H := H)) y
      simp only [convMul_apply, convOne_apply] at hy
      have h_eq : (mul (R := R)).comp
            ((TensorProduct.map (LinearMap.id (R := R) (M := H)) (antipode (R := R))).comp
              comul0) y =
          twist (R := R) ((mul (R := R)).comp
            ((TensorProduct.map (LinearMap.id (R := R) (M := H)) (antipode (R := R))).comp
              (comul (R := R))) y) := by
        simp only [LinearMap.comp_apply, comul0, comulUntwist]
        generalize comul (R := R) y = cy
        induction cy using TensorProduct.inductionOn with
        | tmul a b => simp [← hmul_def, antipode_twist_apply, hmul_twist]
        | add u v hu hv => simp only [map_add, hu, hv]
      change (mul (R := R)) ((TensorProduct.map (LinearMap.id (R := R) (M := H))
        (antipode (R := R))) (comul0 y)) = _
      simp only [LinearMap.comp_apply] at h_eq hy
      rw [h_eq, hy]
      simp
    have h_phi_0 : ∀ z : H,
        Φ ((TensorProduct.map comul0 comul0) (comul0 z)) =
          counit (R := R) z • (one (R := R) (A := H) ⊗ₜ[R] one (R := R) (A := H)) := by
      intro z
      let R1 : (H ⊗[R] H) ⊗[R] H →ₗ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H) :=
        TensorProduct.map (LinearMap.id (R := R) (M := H ⊗[R] H)) comul0
      have h_step1 : (TensorProduct.map comul0 comul0) (comul0 z) =
          R1 ((TensorProduct.assoc R H H H).symm.toLinearMap
            ((TensorProduct.map (LinearMap.id (R := R) (M := H)) comul0) (comul0 z))) := by
        have hz := DFunLike.congr_fun (comulUntwist_coassoc (R := R) (H := H)) z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
        have h_assoc_symm := congrArg (TensorProduct.assoc R H H H).symm.toLinearMap hz
        simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h_assoc_symm
        have h_r1 := congrArg R1 h_assoc_symm.symm
        have h_map_comp : (TensorProduct.map comul0 comul0) (comul0 z) =
            R1 ((TensorProduct.map comul0 (LinearMap.id (R := R) (M := H))) (comul0 z)) := by
          simp only [R1]
          generalize comul0 z = cz
          induction cz using TensorProduct.inductionOn with
          | tmul a b => rfl
          | add u v hu hv =>
            simp only [map_add] at hu hv ⊢
            rw [hu, hv]
        exact h_map_comp.trans (by simpa [R1, LinearMap.comp_apply] using h_r1)
      let Φ1 : H ⊗[R] (H ⊗[R] (H ⊗[R] H)) →ₗ[R] H ⊗[R] H :=
        Φ.comp (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap
      let S3 : H →ₗ[R] (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
        TensorProduct.curry
          (Φ1.comp (TensorProduct.map (LinearMap.id (R := R) (M := H))
            (TensorProduct.assoc R H H H).toLinearMap))
      have h_S3_eval_tmul : ∀ a x y w : H,
          S3 a ((x ⊗ₜ[R] y) ⊗ₜ[R] w) =
            hmul R a (antipode (R := R) w) ⊗ₜ[R] hmul R x (antipode (R := R) y) :=
        fun _ _ _ _ ↦ rfl
      have h_inner_eq : ∀ a b : H,
          Φ (R1 ((TensorProduct.assoc R H H H).symm.toLinearMap (a ⊗ₜ[R] comul0 b))) =
            S3 a ((TensorProduct.assoc R H H H).symm.toLinearMap
              ((TensorProduct.map (LinearMap.id (R := R) (M := H)) comul0) (comul0 b))) := by
        intro a b
        have h_eval : ∀ x y : H,
            Φ (R1 ((TensorProduct.assoc R H H H).symm.toLinearMap (a ⊗ₜ[R] (x ⊗ₜ[R] y)))) =
              S3 a ((TensorProduct.assoc R H H H).symm.toLinearMap (x ⊗ₜ[R] comul0 y)) := by
          intro x y
          simp only [R1, S3, Φ1, Φ, TensorProduct.curry_apply, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply]
          generalize comul0 y = cy
          induction cy using TensorProduct.inductionOn with
          | tmul y₁ y₂ => rfl
          | add u v hu hv =>
            simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
            rw [hu, hv]
        generalize comul0 b = cb
        induction cb using TensorProduct.inductionOn with
        | tmul x y => exact h_eval x y
        | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
          rw [hu, hv]
      have h_S3_coassoc : ∀ a b : H,
          Φ (R1 ((TensorProduct.assoc R H H H).symm.toLinearMap (a ⊗ₜ[R] comul0 b))) =
            S3 a ((TensorProduct.map comul0 (LinearMap.id (R := R) (M := H))) (comul0 b)) := by
        intro a b
        rw [h_inner_eq]
        have hb := DFunLike.congr_fun (comulUntwist_coassoc (R := R) (H := H)) b
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hb
        change S3 a ((TensorProduct.assoc R H H H).symm.toLinearMap
            ((TensorProduct.map (LinearMap.id (R := R) (M := H)) comulUntwist)
              (comulUntwist b))) = _
        rw [hb]
        simp [LinearEquiv.symm_apply_apply]
        rfl
      have h_S3_eval : ∀ a b : H,
          S3 a ((TensorProduct.map comul0 (LinearMap.id (R := R) (M := H))) (comul0 b)) =
            hmul R a (antipode (R := R) b) ⊗ₜ[R] one (R := R) (A := H) := by
        intro a b
        have hb_ant : ∀ y b' : H,
            S3 a (comul0 y ⊗ₜ[R] b') =
              counit (R := R) y •
                (hmul R a (antipode (R := R) b') ⊗ₜ[R] one (R := R) (A := H)) := by
          intro y b'
          have hy := h_antipode0 y
          simp only [LinearMap.comp_apply] at hy
          have h_eq : S3 a (comul0 y ⊗ₜ[R] b') =
              hmul R a (antipode (R := R) b') ⊗ₜ[R]
                ((mul (R := R)) ((TensorProduct.map (LinearMap.id (R := R) (M := H))
                  (antipode (R := R))) (comul0 y))) := by
            generalize comul0 y = cy
            induction cy using TensorProduct.inductionOn with
            | tmul y₁ y₂ => simp [h_S3_eval_tmul, ← hmul_def]
            | add u v hu hv =>
              simp only [TensorProduct.add_tmul, map_add, hu, hv, TensorProduct.tmul_add]
          rw [h_eq, hy, TensorProduct.tmul_smul]
        have hb_counit := comulUntwist_counit_left (R := R) b
        have h_sum : ∀ cb : H ⊗[R] H,
            S3 a ((TensorProduct.map comul0 (LinearMap.id (R := R) (M := H))) cb) =
              hmul R a (antipode (R := R) ((TensorProduct.lid R H)
                ((TensorProduct.map (counit (R := R)) (LinearMap.id (R := R) (M := H))) cb)))
                  ⊗ₜ[R] one (R := R) (A := H) := by
          intro cb
          induction cb using TensorProduct.inductionOn with
          | tmul y b' =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, hb_ant,
              map_smul, hmul_smul, TensorProduct.smul_tmul']
          | add u v hu hv =>
            simp only [map_add] at hu hv ⊢
            rw [hu, hv, ← TensorProduct.add_tmul, ← hmul_add]
        rw [h_sum (comul0 b)]
        exact congrArg (fun t ↦ hmul R a (antipode (R := R) t) ⊗ₜ[R] one (R := R) (A := H))
          hb_counit
      have h_final : ∀ cb : H ⊗[R] H,
          Φ (R1 ((TensorProduct.assoc R H H H).symm.toLinearMap
              ((TensorProduct.map (LinearMap.id (R := R) (M := H)) comul0) cb))) =
            ((mul (R := R)).comp (TensorProduct.map (LinearMap.id (R := R) (M := H))
              (antipode (R := R))) cb) ⊗ₜ[R] one (R := R) (A := H) := by
        intro cb
        induction cb using TensorProduct.inductionOn with
        | tmul a b =>
          simpa [← hmul_def] using (h_S3_coassoc a b).trans (h_S3_eval a b)
        | add u v hu hv =>
          simp only [map_add] at hu hv ⊢
          rw [hu, hv, ← TensorProduct.add_tmul]
      change Φ ((TensorProduct.map comul0 comul0) (comul0 z)) = _
      rw [h_step1, h_final (comul0 z)]
      change ((mul (R := R)).comp
          ((TensorProduct.map (LinearMap.id (R := R) (M := H)) (antipode (R := R))).comp comul0)
          z) ⊗ₜ[R] one (R := R) (A := H) = _
      rw [h_antipode0 z, TensorProduct.smul_tmul']
    rw [h_conv_eq]
    have hc_eq := DFunLike.congr_fun h_comul_comul x
    change Φ (((TensorProduct.map (comul (R := R)) (comul (R := R))).comp (comul (R := R))) x) = _
    rw [hc_eq]
    change (Φ.comp (TensorProduct.map twistInv2T twistInv2T)) _ = _
    rw [h_phi_tw, LinearMap.comp_apply]
    change twistInv2T (Φ ((TensorProduct.map comul0 comul0) (comul0 x))) = _
    rw [h_phi_0 x]
    simp [twistInv2T, twistInv2, convOne_apply]
  exact DFunLike.congr_fun (eq_of_convMul_eq_convOne hL hK h_left h_right) h

end MonoidalHomHopfAlgebraAntipodeComul

section MonoidalHomHopfAlgebraBase

variable {R : Type*} [CommRing R]

/-- The base ring `R` as a monoidal Hom-Hopf algebra with `antipode = id`. -/
instance instMonoidalHomHopfAlgebraBase : MonoidalHomHopfAlgebra R R where
  antipode := LinearMap.id
  antipode_twist := rfl
  mul_antipode_comul := by
    apply LinearMap.ext
    intro r
    change (mul (R := R)) ((TensorProduct.map LinearMap.id LinearMap.id) (comul (R := R) r)) =
      counit (R := R) r • (one (R := R) (A := R))
    simp [← hmul_def]
  mul_comul_antipode := by
    apply LinearMap.ext
    intro r
    change (mul (R := R)) ((TensorProduct.map LinearMap.id LinearMap.id) (comul (R := R) r)) =
      counit (R := R) r • (one (R := R) (A := R))
    simp [← hmul_def]

@[simp]
theorem antipode_base (r : R) : antipode (R := R) r = r := rfl

end MonoidalHomHopfAlgebraBase

end MonoidalHom
