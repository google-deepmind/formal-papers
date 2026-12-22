module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.AlgebraicGeometry.Moduli.Shtuka.UntiltChart
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# Arc Evaluations, Parahoric Preimages, Pro-Unipotent Kernels, and Affine Flag Quotients

For a commutative ring $R$ and finite index type $m$, building on `LoopGL m R`, `arcGL m R`, and
`AlgGrGL m R` (`PaperLib.AlgebraicGeometry.Moduli.Shtuka.UntiltChart`), this module constructs
$\mathrm{GL}_m(R[[t]]) \simeq \mathrm{L}^+\mathrm{GL}_m(R)$, the split evaluation at $t = 0$, the
pro-unipotent kernel $\mathcal{K}_m^+(R)$, parahoric preimages $\mathcal{P}_H(R)$ and coset spaces
$\mathcal{Fl}_{m, H}(R)$, the Iwahori and pro-Iwahori subgroups $\mathcal{I}_m(R)$ and
$\mathcal{I}_m^+(R)$ with torus Levi quotient $(R^\times)^m$, equivariant Grassmannian projections
and complete-flag base-fiber identifications, and nontriviality/subgroup-separation witnesses.

## Main declarations

* `AlgebraicGeometry.Parahoric.arcMulEquiv`, `AlgebraicGeometry.Parahoric.arcEvalHom`,
  `AlgebraicGeometry.Parahoric.arcSectionHom`: isomorphism
  $\mathrm{GL}_m(R[[t]]) \simeq \mathrm{L}^+\mathrm{GL}_m(R)$, evaluation at $t = 0$, and section.
* `AlgebraicGeometry.Parahoric.proUnipotentArcSubgroup`,
  `AlgebraicGeometry.Parahoric.arcPreimageSubgroup`,
  `AlgebraicGeometry.Parahoric.parahoricSubgroup`, `AlgebraicGeometry.Parahoric.ParahoricFlag`:
  pro-unipotent kernel, arc preimage, parahoric preimage, and parahoric flag coset space.
* `AlgebraicGeometry.Parahoric.iwahoriSubgroup`, `AlgebraicGeometry.Parahoric.proIwahoriSubgroup`,
  `AlgebraicGeometry.Parahoric.AffineFlag`, `AlgebraicGeometry.Parahoric.iwahoriDiagHom`,
  `AlgebraicGeometry.Parahoric.iwahoriDiagSectionHom`,
  `AlgebraicGeometry.Parahoric.iwahoriLeviMulEquiv`: Iwahori subgroup, pro-Iwahori radical, affine
  flag space, split diagonal character, and torus Levi isomorphism.
* `AlgebraicGeometry.Parahoric.parahoricFlagProj`, `AlgebraicGeometry.Parahoric.parahoricToAlgGr`,
  `AlgebraicGeometry.Parahoric.affineFlagToAlgGr`, `AlgebraicGeometry.Parahoric.arcQuotientEquiv`,
  `AlgebraicGeometry.Parahoric.arcToBaseFiberEquiv`, `AlgebraicGeometry.Parahoric.baseFiberEquiv`,
  `AlgebraicGeometry.Parahoric.arcIwahoriQuotientEquivCompleteFlag`,
  `AlgebraicGeometry.Parahoric.affineFlagBaseFiberEquivCompleteFlag`: equivariant projections and
  base-fiber equivalences.
* `AlgebraicGeometry.Parahoric.instNontrivialAffineFlag`,
  `AlgebraicGeometry.Parahoric.iwahoriSubgroup_ne_arcGL`,
  `AlgebraicGeometry.Parahoric.proUnipotentArcSubgroup_ne_proIwahoriSubgroup`,
  `AlgebraicGeometry.Parahoric.proIwahoriSubgroup_ne_iwahoriSubgroup`,
  `AlgebraicGeometry.Parahoric.proIwahoriSubgroup_fin_two_int_ne_iwahoriSubgroup`: nontriviality
  and strict subgroup separation witnesses.
-/

@[expose] public section

namespace AlgebraicGeometry.Parahoric

open PaperLib.AlgebraicGeometry.Shtuka

section ParahoricGeneral

variable {m : Type*} [DecidableEq m] [Fintype m] {R : Type*} [CommRing R]

/-- Canonical group isomorphism $\alpha_{m, R} : \mathrm{GL}_m(R[[t]]) \xrightarrow{\sim}
\mathrm{L}^+\mathrm{GL}_m(R)$ induced by $\iota_R : R[[t]] \hookrightarrow R((t))$. -/
noncomputable def arcMulEquiv : Matrix.GeneralLinearGroup m (PowerSeries R) ≃* arcGL m R :=
  (MonoidHom.ofInjective (Matrix.GeneralLinearGroup.map_injective (n := m)
    (f := algebraMap (PowerSeries R) (LaurentSeries R)) HahnSeries.ofPowerSeries_injective)).trans
    (MulEquiv.subgroupCongr (arcGL_def m R).symm)

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.arcMulEquiv`. -/
theorem arcMulEquiv_def :
    (arcMulEquiv : Matrix.GeneralLinearGroup m (PowerSeries R) ≃* arcGL m R) =
      (MonoidHom.ofInjective (Matrix.GeneralLinearGroup.map_injective (n := m)
        (f := algebraMap (PowerSeries R) (LaurentSeries R))
        HahnSeries.ofPowerSeries_injective)).trans (MulEquiv.subgroupCongr (arcGL_def m R).symm) :=
  rfl

/-- Coercing `arcMulEquiv g` to `LoopGL m R` agrees with mapping along `R[[t]] → R((t))`. -/
@[simp, grind =] theorem coe_arcMulEquiv_apply (g : Matrix.GeneralLinearGroup m (PowerSeries R)) :
    (arcMulEquiv g : LoopGL m R) =
      Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R)) g := by
  simp [arcMulEquiv_def, MonoidHom.ofInjective_apply]

/-- Mapping `arcMulEquiv.symm g` along `R[[t]] → R((t))` recovers `(g : LoopGL m R)`. -/
@[simp, grind =] theorem map_arcMulEquiv_symm_apply (g : arcGL m R) :
    Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R))
        (arcMulEquiv.symm g) = (g : LoopGL m R) := by simp [arcMulEquiv_def]

/-- `arcMulEquiv.symm` cancels the map of a matrix in `GL_m(R[[t]])` into `arcGL m R`. -/
@[simp, grind =]
theorem arcMulEquiv_symm_mk_map (g : Matrix.GeneralLinearGroup m (PowerSeries R))
    (hg : Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R)) g ∈
      arcGL m R) :
    arcMulEquiv.symm ⟨Matrix.GeneralLinearGroup.map
      (algebraMap (PowerSeries R) (LaurentSeries R)) g, hg⟩ = g :=
  arcMulEquiv.injective (Subtype.ext (by simp))

/-- Arc evaluation $\mathrm{ev}_{m, R} : \mathrm{L}^+\mathrm{GL}_m(R) \to \mathrm{GL}_m(R)$ at
$t = 0$. -/
noncomputable def arcEvalHom : arcGL m R →* Matrix.GeneralLinearGroup m R :=
  (Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := R))).comp
    arcMulEquiv.symm.toMonoidHom

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.arcEvalHom`. -/
theorem arcEvalHom_def :
    (arcEvalHom : arcGL m R →* Matrix.GeneralLinearGroup m R) =
      (Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := R))).comp
        arcMulEquiv.symm.toMonoidHom := rfl

/-- Pointwise evaluation formula for `AlgebraicGeometry.Parahoric.arcEvalHom`. -/
theorem arcEvalHom_apply (g : arcGL m R) :
    arcEvalHom g =
      Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := R)) (arcMulEquiv.symm g) := rfl

/-- Evaluating `arcMulEquiv g` at `t = 0` applies `PowerSeries.constantCoeff` entrywise. -/
@[simp, grind =] theorem arcEvalHom_arcMulEquiv (g : Matrix.GeneralLinearGroup m (PowerSeries R)) :
    arcEvalHom (arcMulEquiv g) =
      Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := R)) g := by
  simp [arcEvalHom_def]

/-- The `(i, j)` matrix entry of `arcEvalHom g` is the `t^0` coefficient of
`(g : LoopGL m R) i j`. -/
@[simp, grind =] theorem coe_arcEvalHom_apply (g : arcGL m R) (i j : m) :
    (arcEvalHom g : Matrix m m R) i j = ((g : LoopGL m R) i j).coeff 0 := by
  have hEntry : (g : LoopGL m R) i j =
      algebraMap (PowerSeries R) (LaurentSeries R) ((arcMulEquiv.symm g) i j) := by
    simpa only [Matrix.GeneralLinearGroup.map_apply] using
      congrArg (fun M : LoopGL m R ↦ (M : Matrix m m (LaurentSeries R)) i j)
        (map_arcMulEquiv_symm_apply g).symm
  rw [hEntry]
  change PowerSeries.constantCoeff ((arcMulEquiv.symm g) i j) =
    (HahnSeries.ofPowerSeries ℤ R ((arcMulEquiv.symm g) i j)).coeff (0 : ℕ)
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Constant-arc section $\mathrm{sec}_{m, R} : \mathrm{GL}_m(R) \to \mathrm{L}^+\mathrm{GL}_m(R)$
induced by `PowerSeries.C`. -/
noncomputable def arcSectionHom : Matrix.GeneralLinearGroup m R →* arcGL m R :=
  arcMulEquiv.toMonoidHom.comp (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := R)))

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.arcSectionHom`. -/
theorem arcSectionHom_def :
    (arcSectionHom : Matrix.GeneralLinearGroup m R →* arcGL m R) =
      arcMulEquiv.toMonoidHom.comp (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := R))) := rfl

/-- Pointwise evaluation formula for `AlgebraicGeometry.Parahoric.arcSectionHom`. -/
theorem arcSectionHom_apply (g : Matrix.GeneralLinearGroup m R) :
    arcSectionHom g = arcMulEquiv (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := R)) g) := rfl

/-- Coercing `arcSectionHom g` to `LoopGL m R` embeds `g` via `PowerSeries.C` and
`R[[t]] → R((t))`. -/
@[simp, grind =] theorem coe_arcSectionHom_apply (g : Matrix.GeneralLinearGroup m R) :
    (arcSectionHom g : LoopGL m R) =
      Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R))
        (Matrix.GeneralLinearGroup.map (PowerSeries.C (R := R)) g) := by simp [arcSectionHom_def]

/-- Pulling `arcSectionHom g` back along `arcMulEquiv.symm` yields the constant power-series
matrix. -/
@[simp, grind =] theorem arcMulEquiv_symm_arcSectionHom (g : Matrix.GeneralLinearGroup m R) :
    arcMulEquiv.symm (arcSectionHom g) =
      Matrix.GeneralLinearGroup.map (PowerSeries.C (R := R)) g := by simp [arcSectionHom_def]

/-- Splitting identity $\mathrm{ev}_{m, R} \circ \mathrm{sec}_{m, R} =
\mathrm{id}_{\mathrm{GL}_m(R)}$. -/
@[simp, grind =] theorem arcEvalHom_comp_arcSectionHom :
    (arcEvalHom (m := m) (R := R)).comp arcSectionHom =
      MonoidHom.id (Matrix.GeneralLinearGroup m R) := by
  ext g i j; simp [arcEvalHom_def, arcSectionHom_def]

/-- Pointwise splitting identity $\mathrm{ev}_{m, R}(\mathrm{sec}_{m, R}(g)) = g$. -/
@[simp, grind =] theorem arcEvalHom_arcSectionHom (g : Matrix.GeneralLinearGroup m R) :
    arcEvalHom (arcSectionHom g) = g := DFunLike.congr_fun arcEvalHom_comp_arcSectionHom g

/-- Surjectivity of $\mathrm{ev}_{m, R}$. -/
theorem arcEvalHom_surjective : Function.Surjective (arcEvalHom (m := m) (R := R)) :=
  Function.LeftInverse.surjective arcEvalHom_arcSectionHom

/-- Injectivity of $\mathrm{sec}_{m, R}$. -/
theorem arcSectionHom_injective : Function.Injective (arcSectionHom (m := m) (R := R)) :=
  Function.LeftInverse.injective arcEvalHom_arcSectionHom

variable (m R) in
/-- Pro-unipotent first congruence arc subgroup $\mathcal{K}_m^+(R) =
\mathrm{im}(\ker(\mathrm{ev}_{m, R}) \hookrightarrow \mathrm{L}\mathrm{GL}_m(R))$. -/
noncomputable def proUnipotentArcSubgroup : Subgroup (LoopGL m R) :=
  (arcEvalHom (m := m) (R := R)).ker.map (arcGL m R).subtype

variable (m R) in
/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.proUnipotentArcSubgroup`. -/
theorem proUnipotentArcSubgroup_def :
    proUnipotentArcSubgroup m R = (arcEvalHom (m := m) (R := R)).ker.map (arcGL m R).subtype := rfl

/-- Membership characterization for `AlgebraicGeometry.Parahoric.proUnipotentArcSubgroup`. -/
@[grind =] theorem mem_proUnipotentArcSubgroup_iff {g : LoopGL m R} :
    g ∈ proUnipotentArcSubgroup m R ↔ ∃ hg : g ∈ arcGL m R, arcEvalHom ⟨g, hg⟩ = 1 :=
  ⟨fun ⟨⟨_, hg'⟩, hker, hEq⟩ ↦ hEq ▸ ⟨hg', hker⟩, fun ⟨hg, hker⟩ ↦ ⟨⟨g, hg⟩, hker, rfl⟩⟩

variable (m R) in
/-- Identification of $\mathcal{K}_m^+(R)$ with $\mathrm{im}(\ker\,\mathrm{GL}_m(\varepsilon_R)
\hookrightarrow \mathrm{L}\mathrm{GL}_m(R))$. -/
theorem proUnipotentArcSubgroup_eq_map_ker_constantCoeff :
    proUnipotentArcSubgroup m R =
      (Matrix.GeneralLinearGroup.map (n := m) (PowerSeries.constantCoeff (R := R))).ker.map
        (Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R))) := by
  ext g; rw [mem_proUnipotentArcSubgroup_iff, Subgroup.mem_map]
  refine ⟨fun ⟨hg, hker⟩ ↦ ⟨arcMulEquiv.symm ⟨g, hg⟩, ?_, map_arcMulEquiv_symm_apply ⟨g, hg⟩⟩, ?_⟩
  · rwa [MonoidHom.mem_ker, ← arcEvalHom_apply]
  · rintro ⟨g₀, hg₀, rfl⟩
    exact ⟨mem_arcGL_iff.mpr ⟨g₀, rfl⟩, by rwa [arcEvalHom_apply, arcMulEquiv_symm_mk_map]⟩

/-- Arc-level preimage subgroup $H_{\mathrm{arc}}(R) = \mathrm{ev}_{m, R}^{-1}(H) \le
\mathrm{L}^+\mathrm{GL}_m(R)$. -/
noncomputable def arcPreimageSubgroup (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    Subgroup (arcGL m R) := H.comap arcEvalHom

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.arcPreimageSubgroup`. -/
theorem arcPreimageSubgroup_def (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    arcPreimageSubgroup H = H.comap arcEvalHom := rfl

/-- Membership characterization for `AlgebraicGeometry.Parahoric.arcPreimageSubgroup`. -/
@[simp, grind =]
theorem mem_arcPreimageSubgroup_iff {H : Subgroup (Matrix.GeneralLinearGroup m R)}
    {g : arcGL m R} : g ∈ arcPreimageSubgroup H ↔ arcEvalHom g ∈ H := Iff.rfl

/-- The kernel of `arcEvalHom` is contained in `arcPreimageSubgroup H` for every subgroup `H`. -/
theorem ker_arcEvalHom_le_arcPreimageSubgroup (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    (arcEvalHom (m := m) (R := R)).ker ≤ arcPreimageSubgroup H := fun _ hx ↦ by
  rw [mem_arcPreimageSubgroup_iff, MonoidHom.mem_ker.mp hx]; exact H.one_mem

/-- The image of `arcPreimageSubgroup H` under `arcEvalHom` equals `H`. -/
@[simp, grind =]
theorem map_arcEvalHom_arcPreimageSubgroup (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    (arcPreimageSubgroup H).map arcEvalHom = H :=
  Subgroup.map_comap_eq_self_of_surjective arcEvalHom_surjective H

/-- Parahoric preimage subgroup $\mathcal{P}_H(R) = \mathrm{im}(H_{\mathrm{arc}}(R) \hookrightarrow
\mathrm{L}\mathrm{GL}_m(R))$. -/
noncomputable def parahoricSubgroup (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    Subgroup (LoopGL m R) := (arcPreimageSubgroup H).map (arcGL m R).subtype

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.parahoricSubgroup`. -/
theorem parahoricSubgroup_def (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    parahoricSubgroup H = (arcPreimageSubgroup H).map (arcGL m R).subtype := rfl

/-- Membership characterization for `AlgebraicGeometry.Parahoric.parahoricSubgroup`. -/
@[grind =]
theorem mem_parahoricSubgroup_iff {H : Subgroup (Matrix.GeneralLinearGroup m R)} {g : LoopGL m R} :
    g ∈ parahoricSubgroup H ↔ ∃ hg : g ∈ arcGL m R, arcEvalHom ⟨g, hg⟩ ∈ H :=
  ⟨fun ⟨⟨_, hg'⟩, hmem, hEq⟩ ↦ hEq ▸ ⟨hg', hmem⟩, fun ⟨hg, hmem⟩ ↦ ⟨⟨g, hg⟩, hmem, rfl⟩⟩

/-- Pulling `parahoricSubgroup H` back to `arcGL m R` recovers `arcPreimageSubgroup H`. -/
@[simp, grind =]
theorem subgroupOf_arcGL_parahoricSubgroup (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    (parahoricSubgroup H).subgroupOf (arcGL m R) = arcPreimageSubgroup H :=
  Subgroup.comap_map_eq_self_of_injective (arcGL m R).subtype_injective (arcPreimageSubgroup H)

/-- General parahoric flag coset space $\mathcal{Fl}_{m, H}(R) = \mathrm{L}\mathrm{GL}_m(R) /
\mathcal{P}_H(R)$. -/
abbrev ParahoricFlag (H : Subgroup (Matrix.GeneralLinearGroup m R)) : Type _ :=
  LoopGL m R ⧸ parahoricSubgroup H

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.ParahoricFlag`. -/
theorem parahoricFlag_def (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    ParahoricFlag H = (LoopGL m R ⧸ parahoricSubgroup H) := rfl

/-- Inclusion $\mathcal{K}_m^+(R) \le \mathcal{P}_H(R)$ for every $H \le \mathrm{GL}_m(R)$. -/
theorem proUnipotentArcSubgroup_le_parahoricSubgroup
    (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    proUnipotentArcSubgroup m R ≤ parahoricSubgroup H :=
  Subgroup.map_mono (ker_arcEvalHom_le_arcPreimageSubgroup H)

/-- Inclusion $\mathcal{P}_H(R) \le \mathrm{L}^+\mathrm{GL}_m(R)$ for every $H \le
\mathrm{GL}_m(R)$. -/
theorem parahoricSubgroup_le_arcGL (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    parahoricSubgroup H ≤ arcGL m R := by rintro _ ⟨x, -, rfl⟩; exact x.property

/-- Boundary identity $\mathcal{P}_{\{\mathbf{1}\}}(R) = \mathcal{K}_m^+(R)$. -/
@[simp, grind =] theorem parahoricSubgroup_bot :
    parahoricSubgroup (⊥ : Subgroup (Matrix.GeneralLinearGroup m R)) =
      proUnipotentArcSubgroup m R := rfl

/-- Boundary identity $\mathcal{P}_{\mathrm{GL}_m(R)}(R) = \mathrm{L}^+\mathrm{GL}_m(R)$. -/
@[simp, grind =] theorem parahoricSubgroup_top :
    parahoricSubgroup (⊤ : Subgroup (Matrix.GeneralLinearGroup m R)) = arcGL m R := by
  rw [parahoricSubgroup_def, arcPreimageSubgroup_def, Subgroup.comap_top,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- Order reflection and preservation $\mathcal{P}_{H_1}(R) \le \mathcal{P}_{H_2}(R) \iff H_1 \le
H_2$. -/
@[simp, grind =]
theorem parahoricSubgroup_le_iff {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)} :
    parahoricSubgroup H₁ ≤ parahoricSubgroup H₂ ↔ H₁ ≤ H₂ := by
  rw [parahoricSubgroup_def, parahoricSubgroup_def,
    Subgroup.map_le_map_iff_of_injective (arcGL m R).subtype_injective]
  refine ⟨fun h g hg ↦ ?_, Subgroup.comap_mono⟩
  simpa [mem_arcPreimageSubgroup_iff] using h (by simpa [mem_arcPreimageSubgroup_iff] using hg :
    arcSectionHom g ∈ arcPreimageSubgroup H₁)

/-- Injectivity of $H \mapsto \mathcal{P}_H(R)$: $\mathcal{P}_{H_1}(R) = \mathcal{P}_{H_2}(R) \iff
H_1 = H_2$. -/
@[simp, grind =] theorem parahoricSubgroup_inj {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)} :
    parahoricSubgroup H₁ = parahoricSubgroup H₂ ↔ H₁ = H₂ :=
  ⟨fun h ↦ le_antisymm (parahoricSubgroup_le_iff.mp h.le) (parahoricSubgroup_le_iff.mp h.ge),
    fun h ↦ h ▸ rfl⟩

/-- Binary intersection preservation $\mathcal{P}_{H_1 \cap H_2}(R) = \mathcal{P}_{H_1}(R) \cap
\mathcal{P}_{H_2}(R)$. -/
@[simp, grind =]
theorem parahoricSubgroup_inf (H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)) :
    parahoricSubgroup (H₁ ⊓ H₂) = parahoricSubgroup H₁ ⊓ parahoricSubgroup H₂ := by
  ext g; simp only [Subgroup.mem_inf, mem_parahoricSubgroup_iff]
  exact ⟨fun ⟨hg, h₁, h₂⟩ ↦ ⟨⟨hg, h₁⟩, ⟨hg, h₂⟩⟩, fun ⟨⟨hg, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hg, h₁, h₂⟩⟩

/-- Canonical $\mathrm{L}\mathrm{GL}_m(R)$-equivariant coset projection
$\pi_{H_1, H_2} : \mathcal{Fl}_{m, H_1}(R) \to \mathcal{Fl}_{m, H_2}(R)$ for $H_1 \le H_2$. -/
noncomputable def parahoricFlagProj {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)}
    (h : H₁ ≤ H₂) : ParahoricFlag H₁ → ParahoricFlag H₂ :=
  Quotient.map' id fun a b (hab : QuotientGroup.leftRel (parahoricSubgroup H₁) a b) ↦
    QuotientGroup.leftRel_apply.mpr
      (parahoricSubgroup_le_iff.mpr h (QuotientGroup.leftRel_apply.mp hab))

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.parahoricFlagProj`. -/
theorem parahoricFlagProj_def {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)} (h : H₁ ≤ H₂) :
    parahoricFlagProj h =
      Quotient.map' id fun a b (hab : QuotientGroup.leftRel (parahoricSubgroup H₁) a b) ↦
        QuotientGroup.leftRel_apply.mpr
          (parahoricSubgroup_le_iff.mpr h (QuotientGroup.leftRel_apply.mp hab)) := rfl

/-- Action of `parahoricFlagProj` on a left coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem parahoricFlagProj_mk {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)} (h : H₁ ≤ H₂)
    (g : LoopGL m R) : parahoricFlagProj h (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

/-- Reflexivity of `parahoricFlagProj`: projection along `le_refl H` is the identity. -/
@[simp] theorem parahoricFlagProj_refl (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    parahoricFlagProj (le_refl H) = id := by
  ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; rfl

/-- Functoriality of `parahoricFlagProj` under composition of subgroup inclusions. -/
@[simp] theorem parahoricFlagProj_comp {H₁ H₂ H₃ : Subgroup (Matrix.GeneralLinearGroup m R)}
    (h₁₂ : H₁ ≤ H₂) (h₂₃ : H₂ ≤ H₃) :
    parahoricFlagProj h₂₃ ∘ parahoricFlagProj h₁₂ = parahoricFlagProj (h₁₂.trans h₂₃) := by
  ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; rfl

/-- Surjectivity of $\pi_{H_1, H_2}$. -/
theorem parahoricFlagProj_surjective {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)}
    (h : H₁ ≤ H₂) : Function.Surjective (parahoricFlagProj h) := fun y ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨QuotientGroup.mk g, rfl⟩

/-- $\mathrm{L}\mathrm{GL}_m(R)$-equivariance of `AlgebraicGeometry.Parahoric.parahoricFlagProj`. -/
@[simp, grind =]
theorem parahoricFlagProj_smul {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)} (h : H₁ ≤ H₂)
    (g : LoopGL m R) (x : ParahoricFlag H₁) :
    parahoricFlagProj h (g • x) = g • parahoricFlagProj h x := by
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective x; rfl

/-- Canonical $\mathrm{L}\mathrm{GL}_m(R)$-equivariant projection
$\pi_H : \mathcal{Fl}_{m, H}(R) \to \mathrm{Gr}_{\mathrm{GL}_m}^{\mathrm{alg}}(R)$. -/
noncomputable def parahoricToAlgGr (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    ParahoricFlag H → AlgGrGL m R :=
  Subgroup.quotientEquivOfEq parahoricSubgroup_top ∘ parahoricFlagProj (le_top : H ≤ ⊤)

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.parahoricToAlgGr`. -/
theorem parahoricToAlgGr_def (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    parahoricToAlgGr H =
      Subgroup.quotientEquivOfEq parahoricSubgroup_top ∘ parahoricFlagProj (le_top : H ≤ ⊤) := rfl

/-- Action of `parahoricToAlgGr` on a left coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem parahoricToAlgGr_mk (H : Subgroup (Matrix.GeneralLinearGroup m R)) (g : LoopGL m R) :
    parahoricToAlgGr H (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

/-- Surjectivity of $\pi_H$. -/
theorem parahoricToAlgGr_surjective (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    Function.Surjective (parahoricToAlgGr H) :=
  (Subgroup.quotientEquivOfEq parahoricSubgroup_top).surjective.comp
    (parahoricFlagProj_surjective (le_top : H ≤ ⊤))

/-- $\mathrm{L}\mathrm{GL}_m(R)$-equivariance of `AlgebraicGeometry.Parahoric.parahoricToAlgGr`. -/
@[simp, grind =]
theorem parahoricToAlgGr_smul (H : Subgroup (Matrix.GeneralLinearGroup m R)) (g : LoopGL m R)
    (x : ParahoricFlag H) : parahoricToAlgGr H (g • x) = g • parahoricToAlgGr H x := by
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective x; rfl

/-- Compatibility of `parahoricToAlgGr` with the transition map `parahoricFlagProj`. -/
@[simp, grind =]
theorem parahoricToAlgGr_parahoricFlagProj {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup m R)}
    (h : H₁ ≤ H₂) (x : ParahoricFlag H₁) :
    parahoricToAlgGr H₂ (parahoricFlagProj h x) = parahoricToAlgGr H₁ x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; rfl

/-- A coset `QuotientGroup.mk g` lies in the base fiber of `parahoricToAlgGr H` iff
`g ∈ arcGL m R`. -/
@[grind =] theorem parahoricToAlgGr_mk_eq_one_iff (H : Subgroup (Matrix.GeneralLinearGroup m R))
    (g : LoopGL m R) :
    parahoricToAlgGr H (QuotientGroup.mk g) = ((1 : LoopGL m R) : AlgGrGL m R) ↔
      g ∈ arcGL m R := by
  rw [parahoricToAlgGr_mk]
  change (QuotientGroup.mk g : AlgGrGL m R) = QuotientGroup.mk 1 ↔ g ∈ arcGL m R
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]

/-- Canonical $\mathrm{L}^+\mathrm{GL}_m(R)$-equivariant bijection
$\overline{\mathrm{ev}}_{m, R, H} : \mathrm{L}^+\mathrm{GL}_m(R) / H_{\mathrm{arc}}(R)
\xrightarrow{\sim} \mathrm{GL}_m(R) / H$. -/
noncomputable def arcQuotientEquiv (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    (arcGL m R ⧸ arcPreimageSubgroup H) ≃ (Matrix.GeneralLinearGroup m R ⧸ H) :=
  TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe arcEvalHom arcEvalHom_surjective
    (ker_arcEvalHom_le_arcPreimageSubgroup H) (map_arcEvalHom_arcPreimageSubgroup H)

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.arcQuotientEquiv`. -/
theorem arcQuotientEquiv_def (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    arcQuotientEquiv H =
      TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe arcEvalHom arcEvalHom_surjective
        (ker_arcEvalHom_le_arcPreimageSubgroup H) (map_arcEvalHom_arcPreimageSubgroup H) := rfl

/-- Evaluation of `arcQuotientEquiv H` on a left coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem arcQuotientEquiv_mk (H : Subgroup (Matrix.GeneralLinearGroup m R)) (g : arcGL m R) :
    arcQuotientEquiv H (QuotientGroup.mk g) = QuotientGroup.mk (arcEvalHom g) :=
  TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe_mk _ _ _ _ g

/-- Evaluation of `(arcQuotientEquiv H).symm` on a left coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem arcQuotientEquiv_symm_mk (H : Subgroup (Matrix.GeneralLinearGroup m R))
    (g : Matrix.GeneralLinearGroup m R) :
    (arcQuotientEquiv H).symm (QuotientGroup.mk g) = QuotientGroup.mk (arcSectionHom g) :=
  (arcQuotientEquiv H).injective (by simp)

/-- $\mathrm{L}^+\mathrm{GL}_m(R)$-equivariance of `arcQuotientEquiv`. -/
@[simp, grind =]
theorem arcQuotientEquiv_smul (H : Subgroup (Matrix.GeneralLinearGroup m R)) (g : arcGL m R)
    (q : arcGL m R ⧸ arcPreimageSubgroup H) :
    arcQuotientEquiv H (g • q) = arcEvalHom g • arcQuotientEquiv H q := by
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
  change arcQuotientEquiv H (QuotientGroup.mk (g * g')) = _
  rw [arcQuotientEquiv_mk, arcQuotientEquiv_mk, map_mul]; rfl

/-- Canonical bijection identifying $\mathrm{L}^+\mathrm{GL}_m(R) / H_{\mathrm{arc}}(R)$ with the
base fiber $\pi_H^{-1}(\mathbf{1} \cdot \mathrm{L}^+\mathrm{GL}_m(R)) \subseteq
\mathcal{Fl}_{m, H}(R)$. -/
noncomputable def arcToBaseFiberEquiv (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    (arcGL m R ⧸ arcPreimageSubgroup H) ≃
      {x : ParahoricFlag H // parahoricToAlgGr H x = ((1 : LoopGL m R) : AlgGrGL m R)} :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q
      (fun g : arcGL m R ↦
        ⟨QuotientGroup.mk (g : LoopGL m R),
            (parahoricToAlgGr_mk_eq_one_iff H g.val).mpr g.property⟩)
      fun a b hab ↦ Subtype.ext <| Quotient.sound' <| by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        exact Subgroup.mem_map_of_mem (arcGL m R).subtype hab)
    ⟨fun q₁ q₂ hEq ↦ Quotient.inductionOn₂ q₁ q₂
        (fun a b hab ↦ Quotient.sound' <| by
          have hCoset : (QuotientGroup.mk (a : LoopGL m R) : ParahoricFlag H) =
              QuotientGroup.mk (b : LoopGL m R) := congrArg Subtype.val hab
          have hMem : ((a⁻¹ * b : arcGL m R) : LoopGL m R) ∈ parahoricSubgroup H := by
            simpa using QuotientGroup.eq.mp hCoset
          rw [QuotientGroup.leftRel_apply, ← subgroupOf_arcGL_parahoricSubgroup H]
          exact hMem) hEq,
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨QuotientGroup.mk ⟨g, (parahoricToAlgGr_mk_eq_one_iff H g).mp hx⟩, Subtype.ext rfl⟩⟩

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.arcToBaseFiberEquiv`. -/
theorem arcToBaseFiberEquiv_def (H : Subgroup (Matrix.GeneralLinearGroup m R))
    (q : arcGL m R ⧸ arcPreimageSubgroup H) :
    arcToBaseFiberEquiv H q =
      Quotient.liftOn' q
        (fun g : arcGL m R ↦
          ⟨QuotientGroup.mk (g : LoopGL m R),
              (parahoricToAlgGr_mk_eq_one_iff H g.val).mpr g.property⟩)
        fun a b hab ↦ Subtype.ext <| Quotient.sound' <| by
          rw [QuotientGroup.leftRel_apply] at hab ⊢
          exact Subgroup.mem_map_of_mem (arcGL m R).subtype hab := rfl

/-- Underlying parahoric flag coset of `arcToBaseFiberEquiv H (QuotientGroup.mk g)`. -/
@[simp, grind =]
theorem coe_arcToBaseFiberEquiv_mk (H : Subgroup (Matrix.GeneralLinearGroup m R)) (g : arcGL m R) :
    (arcToBaseFiberEquiv H (QuotientGroup.mk g) : ParahoricFlag H) =
      QuotientGroup.mk (g : LoopGL m R) := rfl

/-- Evaluation of `(arcToBaseFiberEquiv H).symm` on an arc-group coset in the base fiber. -/
@[simp, grind =]
theorem arcToBaseFiberEquiv_symm_mk (H : Subgroup (Matrix.GeneralLinearGroup m R)) (g : arcGL m R)
    (hg : parahoricToAlgGr H (QuotientGroup.mk (g : LoopGL m R)) =
      ((1 : LoopGL m R) : AlgGrGL m R)) :
    (arcToBaseFiberEquiv H).symm ⟨QuotientGroup.mk (g : LoopGL m R), hg⟩ = QuotientGroup.mk g :=
  (arcToBaseFiberEquiv H).injective (Subtype.ext (by simp))

/-- $\mathrm{L}^+\mathrm{GL}_m(R)$-equivariance of `arcToBaseFiberEquiv`. -/
@[simp, grind =]
theorem coe_arcToBaseFiberEquiv_smul (H : Subgroup (Matrix.GeneralLinearGroup m R))
    (g : arcGL m R) (q : arcGL m R ⧸ arcPreimageSubgroup H) :
    (arcToBaseFiberEquiv H (g • q) : ParahoricFlag H) =
      (g : LoopGL m R) • (arcToBaseFiberEquiv H q : ParahoricFlag H) := by
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
  change (arcToBaseFiberEquiv H (QuotientGroup.mk (g * g')) : ParahoricFlag H) = _
  rw [coe_arcToBaseFiberEquiv_mk, coe_arcToBaseFiberEquiv_mk]; rfl

/-- Canonical bijection identifying the Grassmannian base fiber of $\pi_H$ with
$\mathrm{GL}_m(R) / H$. -/
noncomputable def baseFiberEquiv (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    {x : ParahoricFlag H // parahoricToAlgGr H x = ((1 : LoopGL m R) : AlgGrGL m R)} ≃
      (Matrix.GeneralLinearGroup m R ⧸ H) :=
  (arcToBaseFiberEquiv H).symm.trans (arcQuotientEquiv H)

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.baseFiberEquiv`. -/
theorem baseFiberEquiv_def (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    baseFiberEquiv H = (arcToBaseFiberEquiv H).symm.trans (arcQuotientEquiv H) := rfl

/-- Evaluation of `baseFiberEquiv H` on a base-fiber coset represented by `g : arcGL m R`. -/
@[simp, grind =]
theorem baseFiberEquiv_mk_arcGL (H : Subgroup (Matrix.GeneralLinearGroup m R)) (g : arcGL m R)
    (hg : parahoricToAlgGr H (QuotientGroup.mk (g : LoopGL m R)) =
      ((1 : LoopGL m R) : AlgGrGL m R)) :
    baseFiberEquiv H ⟨QuotientGroup.mk (g : LoopGL m R), hg⟩ = QuotientGroup.mk (arcEvalHom g) := by
  simp [baseFiberEquiv_def]

/-- Underlying parahoric flag coset of `(baseFiberEquiv H).symm (QuotientGroup.mk g)`. -/
@[simp, grind =]
theorem coe_baseFiberEquiv_symm_mk (H : Subgroup (Matrix.GeneralLinearGroup m R))
    (g : Matrix.GeneralLinearGroup m R) :
    ((baseFiberEquiv H).symm (QuotientGroup.mk g) : ParahoricFlag H) =
      QuotientGroup.mk (arcSectionHom g : LoopGL m R) := by simp [baseFiberEquiv_def]

end ParahoricGeneral

section IwahoriAndLevi

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]

variable (m R) in
/-- Standard Iwahori subgroup $\mathcal{I}_m(R) = \mathcal{P}_{B_m(R)}(R) \le
\mathrm{L}\mathrm{GL}_m(R)$. -/
noncomputable def iwahoriSubgroup : Subgroup (LoopGL m R) :=
  parahoricSubgroup (TauCeti.upperTriangularGroup m R)

variable (m R) in
/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.iwahoriSubgroup`. -/
theorem iwahoriSubgroup_def :
    iwahoriSubgroup m R = parahoricSubgroup (TauCeti.upperTriangularGroup m R) := rfl

/-- Membership characterization for `AlgebraicGeometry.Parahoric.iwahoriSubgroup`. -/
@[grind =] theorem mem_iwahoriSubgroup_iff {g : LoopGL m R} :
    g ∈ iwahoriSubgroup m R ↔
      ∃ hg : g ∈ arcGL m R, (arcEvalHom ⟨g, hg⟩ : Matrix m m R).IsUpperTriangular := by
  simp [iwahoriSubgroup_def, mem_parahoricSubgroup_iff]

variable (m R) in
/-- Pro-Iwahori subgroup $\mathcal{I}_m^+(R) = \mathcal{P}_{U_m(R)}(R) \le
\mathrm{L}\mathrm{GL}_m(R)$. -/
noncomputable def proIwahoriSubgroup : Subgroup (LoopGL m R) :=
  parahoricSubgroup (TauCeti.upperUnitriangularGroup m R)

variable (m R) in
/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.proIwahoriSubgroup`. -/
theorem proIwahoriSubgroup_def :
    proIwahoriSubgroup m R = parahoricSubgroup (TauCeti.upperUnitriangularGroup m R) := rfl

/-- Membership characterization for `AlgebraicGeometry.Parahoric.proIwahoriSubgroup`. -/
@[grind =] theorem mem_proIwahoriSubgroup_iff {g : LoopGL m R} :
    g ∈ proIwahoriSubgroup m R ↔
      ∃ hg : g ∈ arcGL m R, (arcEvalHom ⟨g, hg⟩ : Matrix m m R).IsUpperUnitriangular := by
  simp [proIwahoriSubgroup_def, mem_parahoricSubgroup_iff]

variable (m R) in
/-- Algebraic affine flag coset space $\mathcal{Fl}_m(R) = \mathrm{L}\mathrm{GL}_m(R) /
\mathcal{I}_m(R)$. -/
abbrev AffineFlag : Type _ := LoopGL m R ⧸ iwahoriSubgroup m R

variable (m R) in
/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.AffineFlag`. -/
theorem affineFlag_def : AffineFlag m R = (LoopGL m R ⧸ iwahoriSubgroup m R) :=
  rfl

variable (m R) in
/-- Inclusion $\mathcal{K}_m^+(R) \le \mathcal{I}_m^+(R)$. -/
theorem proUnipotentArcSubgroup_le_proIwahoriSubgroup :
    proUnipotentArcSubgroup m R ≤ proIwahoriSubgroup m R :=
  proUnipotentArcSubgroup_le_parahoricSubgroup (TauCeti.upperUnitriangularGroup m R)

variable (m R) in
/-- Inclusion $\mathcal{I}_m^+(R) \le \mathcal{I}_m(R)$. -/
theorem proIwahoriSubgroup_le_iwahoriSubgroup :
    proIwahoriSubgroup m R ≤ iwahoriSubgroup m R :=
  parahoricSubgroup_le_iff.mpr
    TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup

variable (m R) in
/-- Inclusion $\mathcal{I}_m(R) \le \mathrm{L}^+\mathrm{GL}_m(R)$. -/
theorem iwahoriSubgroup_le_arcGL : iwahoriSubgroup m R ≤ arcGL m R :=
  parahoricSubgroup_le_arcGL (TauCeti.upperTriangularGroup m R)

/-- Diagonal character $\delta_{m, R} : \mathcal{I}_m(R) \to (R^\times)^m$ composing restricted
arc evaluation with `TauCeti.UpperTriangularGroup.diag`. -/
noncomputable def iwahoriDiagHom : iwahoriSubgroup m R →* (m → Rˣ) :=
  TauCeti.UpperTriangularGroup.diag.comp
    ((arcEvalHom.comp (Subgroup.inclusion (iwahoriSubgroup_le_arcGL m R))).codRestrict
      (TauCeti.upperTriangularGroup m R) fun g ↦ (mem_parahoricSubgroup_iff.mp g.property).2)

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.iwahoriDiagHom`. -/
theorem iwahoriDiagHom_def :
    (iwahoriDiagHom : iwahoriSubgroup m R →* (m → Rˣ)) =
      TauCeti.UpperTriangularGroup.diag.comp
        ((arcEvalHom.comp (Subgroup.inclusion (iwahoriSubgroup_le_arcGL m R))).codRestrict
          (TauCeti.upperTriangularGroup m R) fun g ↦
              (mem_parahoricSubgroup_iff.mp g.property).2) := rfl

/-- The `i`-th diagonal unit of `iwahoriDiagHom g` has value equal to the `t^0` coefficient of
`(g : LoopGL m R) i i`. -/
@[simp, grind =] theorem iwahoriDiagHom_apply_val (g : iwahoriSubgroup m R) (i : m) :
    ((iwahoriDiagHom g i : Rˣ) : R) = ((g : LoopGL m R) i i).coeff 0 := by
  let evalB : iwahoriSubgroup m R →* TauCeti.upperTriangularGroup m R :=
    (arcEvalHom.comp (Subgroup.inclusion (iwahoriSubgroup_le_arcGL m R))).codRestrict
      (TauCeti.upperTriangularGroup m R) fun x ↦ (mem_parahoricSubgroup_iff.mp x.property).2
  change ((TauCeti.UpperTriangularGroup.diag (evalB g) i : Rˣ) : R) = _
  rw [TauCeti.UpperTriangularGroup.diag_apply_val]
  have hCoe : (evalB g : Matrix.GeneralLinearGroup m R) =
      arcEvalHom ⟨g.val, iwahoriSubgroup_le_arcGL m R g.property⟩ := rfl
  rw [hCoe, coe_arcEvalHom_apply]

/-- Diagonal torus section $(R^\times)^m \to \mathcal{I}_m(R)$ composing
`TauCeti.UpperTriangularGroup.diagonalHom` with `arcSectionHom`. -/
noncomputable def iwahoriDiagSectionHom : (m → Rˣ) →* iwahoriSubgroup m R :=
  (((arcGL m R).subtype.comp
      (arcSectionHom.comp (TauCeti.upperTriangularGroup m R).subtype)).codRestrict
    (iwahoriSubgroup m R) fun b ↦
      mem_parahoricSubgroup_iff.mpr ⟨(arcSectionHom b.val).property,
        (arcEvalHom_arcSectionHom b.val).symm ▸ b.property⟩).comp
    TauCeti.UpperTriangularGroup.diagonalHom

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.iwahoriDiagSectionHom`. -/
theorem iwahoriDiagSectionHom_def :
    (iwahoriDiagSectionHom : (m → Rˣ) →* iwahoriSubgroup m R) =
      (((arcGL m R).subtype.comp
          (arcSectionHom.comp (TauCeti.upperTriangularGroup m R).subtype)).codRestrict
        (iwahoriSubgroup m R) fun b ↦
          mem_parahoricSubgroup_iff.mpr ⟨(arcSectionHom b.val).property,
            (arcEvalHom_arcSectionHom b.val).symm ▸ b.property⟩).comp
        TauCeti.UpperTriangularGroup.diagonalHom := rfl

/-- Coercing `iwahoriDiagSectionHom t` to `LoopGL m R` agrees with
`arcSectionHom (Matrix.GeneralLinearGroup.diagonal t)`. -/
@[simp, grind =] theorem coe_iwahoriDiagSectionHom_apply (t : m → Rˣ) :
    (iwahoriDiagSectionHom t : LoopGL m R) =
      (arcSectionHom (Matrix.GeneralLinearGroup.diagonal t) : LoopGL m R) := by
  have hCoe : (iwahoriDiagSectionHom t : LoopGL m R) =
      (arcSectionHom (TauCeti.UpperTriangularGroup.diagonalHom t :
        Matrix.GeneralLinearGroup m R) : LoopGL m R) := rfl
  rw [hCoe, TauCeti.UpperTriangularGroup.coe_diagonalHom]

/-- Splitting identity `iwahoriDiagHom.comp iwahoriDiagSectionHom = id`. -/
@[simp, grind =] theorem iwahoriDiagHom_comp_iwahoriDiagSectionHom :
    (iwahoriDiagHom (m := m) (R := R)).comp iwahoriDiagSectionHom = MonoidHom.id (m → Rˣ) := by
  apply MonoidHom.ext; intro t; funext i; apply Units.ext
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, iwahoriDiagHom_apply_val,
    coe_iwahoriDiagSectionHom_apply, ← coe_arcEvalHom_apply, arcEvalHom_arcSectionHom,
    Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, ite_eq_left rfl]

/-- Pointwise splitting identity `iwahoriDiagHom (iwahoriDiagSectionHom t) = t`. -/
@[simp, grind =] theorem iwahoriDiagHom_iwahoriDiagSectionHom (t : m → Rˣ) :
    iwahoriDiagHom (iwahoriDiagSectionHom t) = t :=
  DFunLike.congr_fun iwahoriDiagHom_comp_iwahoriDiagSectionHom t

/-- Surjectivity of $\delta_{m, R} : \mathcal{I}_m(R) \twoheadrightarrow (R^\times)^m$. -/
theorem iwahoriDiagHom_surjective : Function.Surjective (iwahoriDiagHom (m := m) (R := R)) :=
  Function.LeftInverse.surjective iwahoriDiagHom_iwahoriDiagSectionHom

/-- Injectivity of $(R^\times)^m \hookrightarrow \mathcal{I}_m(R)$. -/
theorem iwahoriDiagSectionHom_injective :
    Function.Injective (iwahoriDiagSectionHom (m := m) (R := R)) :=
  Function.LeftInverse.injective iwahoriDiagHom_iwahoriDiagSectionHom

/-- The kernel of $\delta_{m, R}$ coincides with $\mathcal{I}_m^+(R)$ pulled back to
$\mathcal{I}_m(R)$. -/
theorem ker_iwahoriDiagHom :
    (iwahoriDiagHom (m := m) (R := R)).ker =
      (proIwahoriSubgroup m R).subgroupOf (iwahoriSubgroup m R) := by
  ext g
  rw [MonoidHom.mem_ker, iwahoriDiagHom_def, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    TauCeti.UpperTriangularGroup.ker_diag, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    proIwahoriSubgroup_def, mem_parahoricSubgroup_iff]
  exact ⟨fun h ↦ ⟨iwahoriSubgroup_le_arcGL m R g.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The image of `iwahoriDiagHom.ker` in $\mathrm{L}\mathrm{GL}_m(R)$ is $\mathcal{I}_m^+(R)$. -/
@[simp, grind =] theorem map_subtype_ker_iwahoriDiagHom :
    (iwahoriDiagHom (m := m) (R := R)).ker.map (iwahoriSubgroup m R).subtype =
      proIwahoriSubgroup m R := by
  rw [ker_iwahoriDiagHom,
    Subgroup.map_subgroupOf_eq_of_le (proIwahoriSubgroup_le_iwahoriSubgroup m R)]

/-- Normality of the pro-Iwahori subgroup inside the standard Iwahori subgroup. -/
instance instNormalProIwahoriSubgroupOf :
    ((proIwahoriSubgroup m R).subgroupOf (iwahoriSubgroup m R)).Normal :=
  ker_iwahoriDiagHom (m := m) (R := R) ▸ (iwahoriDiagHom (m := m) (R := R)).normal_ker

/-- Canonical torus Levi group isomorphism
$\mathcal{I}_m(R) / (\mathcal{I}_m^+(R) \cap \mathcal{I}_m(R)) \xrightarrow{\sim} (R^\times)^m$. -/
noncomputable def iwahoriLeviMulEquiv :
    (iwahoriSubgroup m R ⧸ (proIwahoriSubgroup m R).subgroupOf (iwahoriSubgroup m R)) ≃*
      (m → Rˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_iwahoriDiagHom (m := m) (R := R)).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse
      iwahoriDiagHom iwahoriDiagSectionHom iwahoriDiagHom_iwahoriDiagSectionHom)

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.iwahoriLeviMulEquiv`. -/
theorem iwahoriLeviMulEquiv_def :
    (iwahoriLeviMulEquiv :
      (iwahoriSubgroup m R ⧸ (proIwahoriSubgroup m R).subgroupOf (iwahoriSubgroup m R)) ≃*
        (m → Rˣ)) =
      (QuotientGroup.quotientMulEquivOfEq (ker_iwahoriDiagHom (m := m) (R := R)).symm).trans
        (QuotientGroup.quotientKerEquivOfRightInverse
          iwahoriDiagHom iwahoriDiagSectionHom iwahoriDiagHom_iwahoriDiagSectionHom) := rfl

/-- Evaluation of `iwahoriLeviMulEquiv.symm` on `t : m → Rˣ`. -/
@[simp, grind =] theorem iwahoriLeviMulEquiv_symm_apply (t : m → Rˣ) :
    iwahoriLeviMulEquiv.symm t = QuotientGroup.mk (iwahoriDiagSectionHom t) := by
  rw [iwahoriLeviMulEquiv_def, MulEquiv.symm_trans_apply,
    QuotientGroup.quotientKerEquivOfRightInverse_symm_apply, Function.comp_apply]; rfl

/-- Evaluation of `iwahoriLeviMulEquiv` on a quotient coset `QuotientGroup.mk g`. -/
@[simp, grind =] theorem iwahoriLeviMulEquiv_mk (g : iwahoriSubgroup m R) :
    iwahoriLeviMulEquiv
        (QuotientGroup.mk g :
          iwahoriSubgroup m R ⧸ (proIwahoriSubgroup m R).subgroupOf (iwahoriSubgroup m R)) =
      iwahoriDiagHom g := by
  apply iwahoriLeviMulEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply, iwahoriLeviMulEquiv_symm_apply]
  refine QuotientGroup.eq.mpr ?_
  rw [← ker_iwahoriDiagHom, MonoidHom.mem_ker, map_mul, map_inv,
    iwahoriDiagHom_iwahoriDiagSectionHom, inv_mul_cancel]

/-- Canonical $\mathrm{L}\mathrm{GL}_m(R)$-equivariant projection
$\mathcal{Fl}_m(R) \to \mathrm{Gr}_{\mathrm{GL}_m}^{\mathrm{alg}}(R)$. -/
noncomputable def affineFlagToAlgGr : AffineFlag m R → AlgGrGL m R :=
  parahoricToAlgGr (TauCeti.upperTriangularGroup m R)

/-- Definitional unfolding of `AlgebraicGeometry.Parahoric.affineFlagToAlgGr`. -/
theorem affineFlagToAlgGr_def :
    (affineFlagToAlgGr : AffineFlag m R → AlgGrGL m R) =
      parahoricToAlgGr (TauCeti.upperTriangularGroup m R) := rfl

/-- Action of `affineFlagToAlgGr` on a left coset `QuotientGroup.mk g`. -/
@[simp, grind =] theorem affineFlagToAlgGr_mk (g : LoopGL m R) :
    affineFlagToAlgGr (QuotientGroup.mk g : AffineFlag m R) = QuotientGroup.mk g := rfl

/-- Surjectivity of $\mathcal{Fl}_m(R) \twoheadrightarrow
\mathrm{Gr}_{\mathrm{GL}_m}^{\mathrm{alg}}(R)$. -/
theorem affineFlagToAlgGr_surjective : Function.Surjective (affineFlagToAlgGr (m := m) (R := R)) :=
  parahoricToAlgGr_surjective (TauCeti.upperTriangularGroup m R)

/-- $\mathrm{L}\mathrm{GL}_m(R)$-equivariance of `affineFlagToAlgGr`. -/
@[simp, grind =] theorem affineFlagToAlgGr_smul (g : LoopGL m R) (x : AffineFlag m R) :
    affineFlagToAlgGr (g • x) = g • affineFlagToAlgGr x :=
  parahoricToAlgGr_smul (TauCeti.upperTriangularGroup m R) g x

/-- A coset `QuotientGroup.mk g` lies in the base fiber of `affineFlagToAlgGr` iff
`g ∈ arcGL m R`. -/
@[grind =] theorem affineFlagToAlgGr_mk_eq_one_iff (g : LoopGL m R) :
    affineFlagToAlgGr (QuotientGroup.mk g : AffineFlag m R) =
      ((1 : LoopGL m R) : AlgGrGL m R) ↔ g ∈ arcGL m R :=
  parahoricToAlgGr_mk_eq_one_iff (TauCeti.upperTriangularGroup m R) g

end IwahoriAndLevi

section CompleteFlagEquiv

/-- Over a field $K$ with index type $\mathrm{Fin}\,d$, canonical bijection
$\mathrm{L}^+\mathrm{GL}_d(K) / B_d(K)_{\mathrm{arc}} \xrightarrow{\sim} \mathrm{Fl}_d(K^d)$. -/
noncomputable def arcIwahoriQuotientEquivCompleteFlag (d : ℕ) (K : Type*) [Field K] :
    (arcGL (Fin d) K ⧸ arcPreimageSubgroup (TauCeti.upperTriangularGroup (Fin d) K)) ≃
      Module.CompleteFlag K d (Fin d → K) :=
  (arcQuotientEquiv (TauCeti.upperTriangularGroup (Fin d) K)).trans
    Module.CompleteFlag.equivQuotientUpperTriangular

/-- Definitional unfolding of `arcIwahoriQuotientEquivCompleteFlag`. -/
theorem arcIwahoriQuotientEquivCompleteFlag_def (d : ℕ) (K : Type*) [Field K] :
    arcIwahoriQuotientEquivCompleteFlag d K =
      (arcQuotientEquiv (TauCeti.upperTriangularGroup (Fin d) K)).trans
        Module.CompleteFlag.equivQuotientUpperTriangular := rfl

/-- Evaluation of `arcIwahoriQuotientEquivCompleteFlag` on a left coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem arcIwahoriQuotientEquivCompleteFlag_mk (d : ℕ) (K : Type*) [Field K]
    (g : arcGL (Fin d) K) :
    arcIwahoriQuotientEquivCompleteFlag d K (QuotientGroup.mk g) =
      arcEvalHom g • Module.stdCompleteFlag K d := by simp [arcIwahoriQuotientEquivCompleteFlag_def]

/-- $\mathrm{L}^+\mathrm{GL}_d(K)$-equivariance of `arcIwahoriQuotientEquivCompleteFlag`. -/
@[simp, grind =]
theorem arcIwahoriQuotientEquivCompleteFlag_smul (d : ℕ) (K : Type*) [Field K]
    (g : arcGL (Fin d) K)
    (q : arcGL (Fin d) K ⧸ arcPreimageSubgroup (TauCeti.upperTriangularGroup (Fin d) K)) :
    arcIwahoriQuotientEquivCompleteFlag d K (g • q) =
      arcEvalHom g • arcIwahoriQuotientEquivCompleteFlag d K q := by
  simp [arcIwahoriQuotientEquivCompleteFlag_def]

/-- Evaluation of `(arcIwahoriQuotientEquivCompleteFlag d K).symm` on
`g • Module.stdCompleteFlag K d`. -/
@[simp, grind =]
theorem arcIwahoriQuotientEquivCompleteFlag_symm_smul_stdCompleteFlag (d : ℕ) (K : Type*)
    [Field K] (g : Matrix.GeneralLinearGroup (Fin d) K) :
    (arcIwahoriQuotientEquivCompleteFlag d K).symm (g • Module.stdCompleteFlag K d) =
      QuotientGroup.mk (arcSectionHom g) :=
  (arcIwahoriQuotientEquivCompleteFlag d K).injective (by simp)

/-- Over a field $K$ with index type $\mathrm{Fin}\,d$, canonical bijection between the
Grassmannian base fiber of $\mathcal{Fl}_d(K) \to \mathrm{Gr}_{\mathrm{GL}_d}^{\mathrm{alg}}(K)$
and $\mathrm{Fl}_d(K^d)$. -/
noncomputable def affineFlagBaseFiberEquivCompleteFlag (d : ℕ) (K : Type*) [Field K] :
    {x : AffineFlag (Fin d) K //
      affineFlagToAlgGr x = ((1 : LoopGL (Fin d) K) : AlgGrGL (Fin d) K)} ≃
      Module.CompleteFlag K d (Fin d → K) :=
  (baseFiberEquiv (TauCeti.upperTriangularGroup (Fin d) K)).trans
    Module.CompleteFlag.equivQuotientUpperTriangular

/-- Definitional unfolding of `affineFlagBaseFiberEquivCompleteFlag`. -/
theorem affineFlagBaseFiberEquivCompleteFlag_def (d : ℕ) (K : Type*) [Field K] :
    affineFlagBaseFiberEquivCompleteFlag d K =
      (baseFiberEquiv (TauCeti.upperTriangularGroup (Fin d) K)).trans
        Module.CompleteFlag.equivQuotientUpperTriangular := rfl

/-- Evaluation of `affineFlagBaseFiberEquivCompleteFlag` on a base-fiber coset from `arcGL`. -/
@[simp, grind =]
theorem affineFlagBaseFiberEquivCompleteFlag_mk_arcGL (d : ℕ) (K : Type*) [Field K]
    (g : arcGL (Fin d) K)
    (hg : affineFlagToAlgGr (QuotientGroup.mk (g : LoopGL (Fin d) K) : AffineFlag (Fin d) K) =
      ((1 : LoopGL (Fin d) K) : AlgGrGL (Fin d) K)) :
    affineFlagBaseFiberEquivCompleteFlag d K ⟨QuotientGroup.mk (g : LoopGL (Fin d) K), hg⟩ =
      arcEvalHom g • Module.stdCompleteFlag K d := by
  have hg' : parahoricToAlgGr (TauCeti.upperTriangularGroup (Fin d) K)
      (QuotientGroup.mk (g : LoopGL (Fin d) K)) =
        ((1 : LoopGL (Fin d) K) : AlgGrGL (Fin d) K) := hg
  change Module.CompleteFlag.equivQuotientUpperTriangular
    (baseFiberEquiv (TauCeti.upperTriangularGroup (Fin d) K)
      ⟨QuotientGroup.mk (g : LoopGL (Fin d) K), hg'⟩) = _
  rw [baseFiberEquiv_mk_arcGL _ g hg', Module.CompleteFlag.equivQuotientUpperTriangular_mk]

/-- Underlying affine flag coset of `(affineFlagBaseFiberEquivCompleteFlag d K).symm` on
`g • Module.stdCompleteFlag K d`. -/
@[simp, grind =]
theorem coe_affineFlagBaseFiberEquivCompleteFlag_symm_smul_stdCompleteFlag (d : ℕ) (K : Type*)
    [Field K] (g : Matrix.GeneralLinearGroup (Fin d) K) :
    ((affineFlagBaseFiberEquivCompleteFlag d K).symm (g • Module.stdCompleteFlag K d) :
        AffineFlag (Fin d) K) =
      QuotientGroup.mk (arcSectionHom g : LoopGL (Fin d) K) := by
  change ((baseFiberEquiv (TauCeti.upperTriangularGroup (Fin d) K)).symm
    (Module.CompleteFlag.equivQuotientUpperTriangular.symm (g • Module.stdCompleteFlag K d)) :
      ParahoricFlag (TauCeti.upperTriangularGroup (Fin d) K)) = _
  rw [Module.CompleteFlag.equivQuotientUpperTriangular_symm_smul_stdCompleteFlag,
    coe_baseFiberEquiv_symm_mk]; rfl

end CompleteFlagEquiv

section NontrivialityAndSeparation

/-- Over any nontrivial commutative ring $R$ and nonempty finite index type $m$, every parahoric
flag coset space $\mathcal{Fl}_{m, H}(R)$ is nontrivial. -/
scoped instance instNontrivialParahoricFlag {m : Type*} [DecidableEq m] [Fintype m] [Nonempty m]
    {R : Type*} [CommRing R] [Nontrivial R] (H : Subgroup (Matrix.GeneralLinearGroup m R)) :
    Nontrivial (ParahoricFlag H) := (parahoricToAlgGr_surjective H).nontrivial

/-- Over any nontrivial commutative ring $R$ and nonempty finite linearly ordered index type $m$,
the affine flag coset space $\mathcal{Fl}_m(R)$ is nontrivial. -/
scoped instance instNontrivialAffineFlag {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {R : Type*} [CommRing R] [Nontrivial R] : Nontrivial (AffineFlag m R) :=
  affineFlagToAlgGr_surjective.nontrivial

/-- When $|m| \ge 2$ and $R$ is nontrivial, $\mathcal{I}_m(R) \ne \mathrm{L}^+\mathrm{GL}_m(R)$,
witnessed by $I_m + E_{j, i}$ ($i < j$). -/
theorem iwahoriSubgroup_ne_arcGL {m : Type*} [Fintype m] [LinearOrder m] [Nontrivial m]
    {R : Type*} [CommRing R] [Nontrivial R] : iwahoriSubgroup m R ≠ arcGL m R := by
  rw [iwahoriSubgroup_def, ← parahoricSubgroup_top, ne_eq, parahoricSubgroup_inj]
  obtain ⟨i, j, hij⟩ := exists_pair_lt m
  intro hTop
  have hMem : TauCeti.transvectionUnit hij.ne' (1 : R) ∈ TauCeti.upperTriangularGroup m R := by
    rw [hTop]; exact Subgroup.mem_top _
  have hZero : (TauCeti.transvectionUnit hij.ne' (1 : R) : Matrix m m R) j i = 0 :=
    (TauCeti.UpperTriangularGroup.mem_iff.mp hMem) hij
  rw [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne hij.ne', Matrix.single_apply_same, zero_add] at hZero
  exact one_ne_zero hZero

/-- When $|m| \ge 2$ and $R$ is nontrivial, $\mathcal{K}_m^+(R) \ne \mathcal{I}_m^+(R)$, witnessed
by $I_m + E_{i, j}$ ($i < j$). -/
theorem proUnipotentArcSubgroup_ne_proIwahoriSubgroup {m : Type*} [Fintype m] [LinearOrder m]
    [Nontrivial m] {R : Type*} [CommRing R] [Nontrivial R] :
    proUnipotentArcSubgroup m R ≠ proIwahoriSubgroup m R := by
  rw [← parahoricSubgroup_bot, proIwahoriSubgroup_def, ne_eq, parahoricSubgroup_inj]
  obtain ⟨i, j, hij⟩ := exists_pair_lt m
  intro hBot
  have hUpper : (TauCeti.transvectionUnit hij.ne (1 : R) : Matrix m m R).IsUpperTriangular :=
    TauCeti.UpperTriangularGroup.mem_iff.mp
      (TauCeti.transvectionUnit_mem_upperTriangularGroup hij 1)
  have hUni : TauCeti.transvectionUnit hij.ne (1 : R) ∈ TauCeti.upperUnitriangularGroup m R := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨hUpper, fun k ↦ ?_⟩
    rw [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply, ite_eq_right (fun h : i = k ∧ j = k ↦ hij.ne (h.1.trans h.2.symm)),
      add_zero]
  have hEqOne : TauCeti.transvectionUnit hij.ne (1 : R) = 1 := by
    rw [← Subgroup.mem_bot, hBot]; exact hUni
  have hEntry : (TauCeti.transvectionUnit hij.ne (1 : R) : Matrix m m R) i j =
      (1 : Matrix m m R) i j :=
    congrArg (fun g : Matrix.GeneralLinearGroup m R ↦ (g : Matrix m m R) i j) hEqOne
  rw [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne hij.ne, Matrix.single_apply_same, zero_add] at hEntry
  exact one_ne_zero hEntry

/-- When $m$ is nonempty and $R$ admits $u \in R^\times$ with $u \ne 1$, $\mathcal{I}_m^+(R) \ne
\mathcal{I}_m(R)$. -/
theorem proIwahoriSubgroup_ne_iwahoriSubgroup {m : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] {R : Type*} [CommRing R] (hu : ∃ u : Rˣ, u ≠ 1) :
    proIwahoriSubgroup m R ≠ iwahoriSubgroup m R := by
  obtain ⟨u, huNe⟩ := hu; obtain ⟨i₀⟩ := ‹Nonempty m›
  rw [proIwahoriSubgroup_def, iwahoriSubgroup_def, ne_eq, parahoricSubgroup_inj]
  intro hEq
  let d : TauCeti.upperTriangularGroup m R :=
    TauCeti.UpperTriangularGroup.diagonalHom (Function.const m u)
  have hdMem : (d : Matrix.GeneralLinearGroup m R) ∈ TauCeti.upperUnitriangularGroup m R := by
    rw [hEq]; exact d.property
  have hDiagOne := TauCeti.UpperTriangularGroup.diag_eq_one_iff.mpr hdMem
  rw [TauCeti.UpperTriangularGroup.diag_diagonalHom] at hDiagOne
  exact huNe (congrFun hDiagOne i₀)

/-- Concrete integral specialization $\mathcal{I}_2^+(\mathbb{Z}) \ne \mathcal{I}_2(\mathbb{Z})$. -/
theorem proIwahoriSubgroup_fin_two_int_ne_iwahoriSubgroup :
    proIwahoriSubgroup (Fin 2) ℤ ≠ iwahoriSubgroup (Fin 2) ℤ :=
  proIwahoriSubgroup_ne_iwahoriSubgroup ⟨-1, fun h ↦ by simpa using congrArg Units.val h⟩

end NontrivialityAndSeparation

end AlgebraicGeometry.Parahoric
