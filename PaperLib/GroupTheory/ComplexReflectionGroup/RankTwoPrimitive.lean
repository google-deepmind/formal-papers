module

public import PaperLib.GroupTheory.ComplexReflectionGroup.RankTwoGates

/-!
# Rank-Two Primitive Complex Reflection Groups

Explicit unitary reflection realizations inside $\mathrm{GL}_2(\mathbb{C})$ of the nineteen
rank-two primitive Shephard–Todd complex reflection groups $G_4, \dots, G_{22}$ together with
$G(4, 2, 2)$, $G(4, 1, 2)$, $C_3 \times C_3$, $G_4^{(Z^R)}$, and $G_6^{(Z^R)}$, their tetrahedral,
octahedral, and icosahedral subgroup lattices, unitarity, trivial pointwise fixed subspaces, and
reflection rank $2$.

## Main declarations

- `ComplexReflectionGroup.groupG4`–`groupG22`, `groupG422`, `groupG412`, `groupC3Sq`, `groupG4ZR`,
  `groupG6ZR`: rank-two primitive and auxiliary reflection subgroups.
- `ComplexReflectionGroup.isReflectionGroup_groupG4`–`isReflectionGroup_groupG22`,
  `isReflectionGroup_groupG422`: reflection-group generation witnesses.
- `ComplexReflectionGroup.dihedralG212_le_groupG422`, `groupG7_le_groupG11_inf_groupG19`: subgroup
  lattice inclusions inside $G_{11}$ and $G_{19}$.
- `ComplexReflectionGroup.isUnitary_of_mem_groupG422`,
  `isUnitary_of_mem_groupG4`–`isUnitary_of_mem_groupG22`: unitarity of every element on
  $\mathbb{C}^2$.
- `ComplexReflectionGroup.fixedSubmodule_groupG422_eq_bot`,
  `fixedSubmodule_groupG4_eq_bot`–`fixedSubmodule_groupG22_eq_bot`,
  `reflectionRank_eq_two_of_fixedSubmodule_eq_bot`: trivial fixed subspaces and reflection rank
  $2$.

## References

* Shayne Waldron, *The quaternionic systems of imprimitivity for the reflection groups of rank
  two*, arXiv:2601.17075 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
namespace ComplexReflectionGroup
local notation "GL2C" => (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)
local notation "scal" => scalarLinearEquiv ℂ (Fin 2 → ℂ)
local notation "S₀" => shiftReflection ℂ
local notation "F₀" => fourierMatrix
local notation "R₀" => phaseMatrix
local notation "ζ24" => zeta24Unit
local notation "Z₀" => zaunerMatrix
local notation "fZ" => fourierConjZ
local notation "fZ2" => fourierConjZSq
local notation "pF" => phaseConjF
local notation "zR" => zaunerConjR
local notation "pZ" => phaseSqConjZ
local notation "pZ2" => phaseSqConjZSq
local notation "sR" => shiftConjR
local notation "zS" => zaunerConjS
local notation "zRS" => zaunerConjRS
local notation "ωZ" => omegaZaunerMatrix
local notation "τ" => goldenRatio
local notation "λIcos" => icosahedralScale
local notation "uIcos" => icosahedralScaleUnit
local notation "A₀" => icosahedralCore
local notation "M₀" => icosahedralMatrix
local notation "pM" => phaseSqConjM
local notation "pMinv" => phaseSqConjMinv
local notation "zM" => zaunerConjM
local notation "mR2" => icosahedralConjR2
local notation "cl" => Subgroup.closure
local notation "ReflGrp" => Subgroup.IsReflectionGroup
local notation "FixBot" G => Subgroup.fixedSubmodule G = ⊥

private lemma scal_comm_conj (c : ℂˣ) (x y z : GL2C) :
    x * (scal c * y) * z = scal c * (x * y * z) :=
  (by group : _ = (x * scal c) * y * z).trans
    (by rw [(commute_scalarLinearEquiv c x).symm.eq]; group)

private lemma conj_mem {G : Type*} [Group G] {K : Subgroup G} {g x : G}
    (hg : g ∈ K) (hx : x ∈ K) : g * x * g⁻¹ ∈ K := mul_mem (mul_mem hg hx) (inv_mem hg)

private lemma cl₂ {G : Type*} [Group G] {a b : G} {K : Subgroup G} :
    cl ({a, b} : Set G) ≤ K ↔ a ∈ K ∧ b ∈ K := by simp [Set.insert_subset_iff]

private lemma cl₃ {G : Type*} [Group G] {a b c : G} {K : Subgroup G} :
    cl ({a, b, c} : Set G) ≤ K ↔ a ∈ K ∧ b ∈ K ∧ c ∈ K := by simp [Set.insert_subset_iff]

private lemma mem₂₁ {G : Type*} [Group G] {a b : G} : a ∈ cl ({a, b} : Set G) :=
  Subgroup.subset_closure (by simp)

private lemma mem₂₂ {G : Type*} [Group G] {a b : G} : b ∈ cl ({a, b} : Set G) :=
  Subgroup.subset_closure (by simp)

private lemma mem₃₁ {G : Type*} [Group G] {a b c : G} : a ∈ cl ({a, b, c} : Set G) :=
  Subgroup.subset_closure (by simp)

private lemma mem₃₂ {G : Type*} [Group G] {a b c : G} : b ∈ cl ({a, b, c} : Set G) :=
  Subgroup.subset_closure (by simp)

private lemma mem₃₃ {G : Type*} [Group G] {a b c : G} : c ∈ cl ({a, b, c} : Set G) :=
  Subgroup.subset_closure (by simp)

private lemma refl₂ {a b : GL2C} (ha : a.IsReflection) (hb : b.IsReflection) :
    ReflGrp (cl ({a, b} : Set GL2C)) :=
  Subgroup.isReflectionGroup_closure_of_forall_isReflection <| by
    rintro _ (rfl | rfl); exacts [ha, hb]

private lemma refl₃ {a b c : GL2C}
    (ha : a.IsReflection) (hb : b.IsReflection) (hc : c.IsReflection) :
    ReflGrp (cl ({a, b, c} : Set GL2C)) :=
  Subgroup.isReflectionGroup_closure_of_forall_isReflection <| by
    rintro _ (rfl | rfl | rfl); exacts [ha, hb, hc]

section SubgroupDefs
variable {H : Subgroup GL2C}
/-- Tetrahedral group $G_4 = \langle Z, Z^S \rangle$. -/
noncomputable def groupG4 : Subgroup GL2C := cl {Z₀, zS}

theorem groupG4_def : groupG4 = cl {Z₀, zS} := rfl

@[simp, grind =] theorem groupG4_le_iff : groupG4 ≤ H ↔ Z₀ ∈ H ∧ zS ∈ H := cl₂

/-- Tetrahedral group $G_5 = \langle Z, Z^R \rangle$. -/
noncomputable def groupG5 : Subgroup GL2C := cl {Z₀, zR}

theorem groupG5_def : groupG5 = cl {Z₀, zR} := rfl

@[simp, grind =] theorem groupG5_le_iff : groupG5 ≤ H ↔ Z₀ ∈ H ∧ zR ∈ H := cl₂

/-- Tetrahedral group $G_6 = \langle R^2, Z \rangle$. -/
noncomputable def groupG6 : Subgroup GL2C := cl {R₀ ^ 2, Z₀}

theorem groupG6_def : groupG6 = cl {R₀ ^ 2, Z₀} := rfl

@[simp, grind =] theorem groupG6_le_iff : groupG6 ≤ H ↔ R₀ ^ 2 ∈ H ∧ Z₀ ∈ H := cl₂

/-- Maximal tetrahedral group $G_7 = \langle R^2, Z, Z^R \rangle$. -/
noncomputable def groupG7 : Subgroup GL2C := cl {R₀ ^ 2, Z₀, zR}

theorem groupG7_def : groupG7 = cl {R₀ ^ 2, Z₀, zR} := rfl

@[simp, grind =] theorem groupG7_le_iff : groupG7 ≤ H ↔ R₀ ^ 2 ∈ H ∧ Z₀ ∈ H ∧ zR ∈ H := cl₃

/-- Octahedral group $G_8 = \langle R, R^F \rangle$. -/
noncomputable def groupG8 : Subgroup GL2C := cl {R₀, pF}

theorem groupG8_def : groupG8 = cl {R₀, pF} := rfl

@[simp, grind =] theorem groupG8_le_iff : groupG8 ≤ H ↔ R₀ ∈ H ∧ pF ∈ H := cl₂

/-- Octahedral Clifford group $G_9 = \langle F, R \rangle$. -/
noncomputable def groupG9 : Subgroup GL2C := cl {F₀, R₀}

theorem groupG9_def : groupG9 = cl {F₀, R₀} := rfl

@[simp, grind =] theorem groupG9_le_iff : groupG9 ≤ H ↔ F₀ ∈ H ∧ R₀ ∈ H := cl₂

/-- Octahedral group $G_{10} = \langle R, Z \rangle$. -/
noncomputable def groupG10 : Subgroup GL2C := cl {R₀, Z₀}

theorem groupG10_def : groupG10 = cl {R₀, Z₀} := rfl

@[simp, grind =] theorem groupG10_le_iff : groupG10 ≤ H ↔ R₀ ∈ H ∧ Z₀ ∈ H := cl₂

/-- Maximal octahedral group $G_{11} = \langle F, R, Z \rangle$. -/
noncomputable def groupG11 : Subgroup GL2C := cl {F₀, R₀, Z₀}

theorem groupG11_def : groupG11 = cl {F₀, R₀, Z₀} := rfl

@[simp, grind =] theorem groupG11_le_iff : groupG11 ≤ H ↔ F₀ ∈ H ∧ R₀ ∈ H ∧ Z₀ ∈ H := cl₃

/-- Octahedral group $G_{12} = \langle F, F^Z, F^{Z^2} \rangle$. -/
noncomputable def groupG12 : Subgroup GL2C := cl {F₀, fZ, fZ2}

theorem groupG12_def : groupG12 = cl {F₀, fZ, fZ2} := rfl

@[simp, grind =] theorem groupG12_le_iff : groupG12 ≤ H ↔ F₀ ∈ H ∧ fZ ∈ H ∧ fZ2 ∈ H := cl₃

/-- Octahedral group $G_{13} = \langle F, F^Z, R^2 \rangle$. -/
noncomputable def groupG13 : Subgroup GL2C := cl {F₀, fZ, R₀ ^ 2}

theorem groupG13_def : groupG13 = cl {F₀, fZ, R₀ ^ 2} := rfl

@[simp, grind =] theorem groupG13_le_iff : groupG13 ≤ H ↔ F₀ ∈ H ∧ fZ ∈ H ∧ R₀ ^ 2 ∈ H := cl₃

/-- Octahedral group $G_{14} = \langle F, Z \rangle$. -/
noncomputable def groupG14 : Subgroup GL2C := cl {F₀, Z₀}

theorem groupG14_def : groupG14 = cl {F₀, Z₀} := rfl

@[simp, grind =] theorem groupG14_le_iff : groupG14 ≤ H ↔ F₀ ∈ H ∧ Z₀ ∈ H := cl₂

/-- Octahedral group $G_{15} = \langle F, R^2, Z \rangle$. -/
noncomputable def groupG15 : Subgroup GL2C := cl {F₀, R₀ ^ 2, Z₀}

theorem groupG15_def : groupG15 = cl {F₀, R₀ ^ 2, Z₀} := rfl

@[simp, grind =] theorem groupG15_le_iff : groupG15 ≤ H ↔ F₀ ∈ H ∧ R₀ ^ 2 ∈ H ∧ Z₀ ∈ H := cl₃

/-- Icosahedral group $G_{16} = \langle M, M^{R^2} \rangle$. -/
noncomputable def groupG16 : Subgroup GL2C := cl {M₀, mR2}

theorem groupG16_def : groupG16 = cl {M₀, mR2} := rfl

@[simp, grind =] theorem groupG16_le_iff : groupG16 ≤ H ↔ M₀ ∈ H ∧ mR2 ∈ H := cl₂

/-- Icosahedral group $G_{17} = \langle R^2, M \rangle$. -/
noncomputable def groupG17 : Subgroup GL2C := cl {R₀ ^ 2, M₀}

theorem groupG17_def : groupG17 = cl {R₀ ^ 2, M₀} := rfl

@[simp, grind =] theorem groupG17_le_iff : groupG17 ≤ H ↔ R₀ ^ 2 ∈ H ∧ M₀ ∈ H := cl₂

/-- Icosahedral group $G_{18} = \langle Z, M \rangle$. -/
noncomputable def groupG18 : Subgroup GL2C := cl {Z₀, M₀}

theorem groupG18_def : groupG18 = cl {Z₀, M₀} := rfl

@[simp, grind =] theorem groupG18_le_iff : groupG18 ≤ H ↔ Z₀ ∈ H ∧ M₀ ∈ H := cl₂

/-- Maximal icosahedral group $G_{19} = \langle R^2, Z, M \rangle$. -/
noncomputable def groupG19 : Subgroup GL2C := cl {R₀ ^ 2, Z₀, M₀}

theorem groupG19_def : groupG19 = cl {R₀ ^ 2, Z₀, M₀} := rfl

@[simp, grind =] theorem groupG19_le_iff : groupG19 ≤ H ↔ R₀ ^ 2 ∈ H ∧ Z₀ ∈ H ∧ M₀ ∈ H := cl₃

/-- Icosahedral group $G_{20} = \langle Z, Z^M \rangle$. -/
noncomputable def groupG20 : Subgroup GL2C := cl {Z₀, zM}

theorem groupG20_def : groupG20 = cl {Z₀, zM} := rfl

@[simp, grind =] theorem groupG20_le_iff : groupG20 ≤ H ↔ Z₀ ∈ H ∧ zM ∈ H := cl₂

/-- Icosahedral group $G_{21} = \langle R^2, Z^M \rangle$. -/
noncomputable def groupG21 : Subgroup GL2C := cl {R₀ ^ 2, zM}

theorem groupG21_def : groupG21 = cl {R₀ ^ 2, zM} := rfl

@[simp, grind =] theorem groupG21_le_iff : groupG21 ≤ H ↔ R₀ ^ 2 ∈ H ∧ zM ∈ H := cl₂

/-- Icosahedral group $G_{22} = \langle R^2, (R^2)^Z, (R^2)^M \rangle$. -/
noncomputable def groupG22 : Subgroup GL2C := cl {R₀ ^ 2, pZ, pM}

theorem groupG22_def : groupG22 = cl {R₀ ^ 2, pZ, pM} := rfl

@[simp, grind =] theorem groupG22_le_iff : groupG22 ≤ H ↔ R₀ ^ 2 ∈ H ∧ pZ ∈ H ∧ pM ∈ H := cl₃

/-- Imprimitive normal subgroup $G(4, 2, 2) = \langle R^2, (R^2)^Z, (R^2)^{Z^2} \rangle$. -/
noncomputable def groupG422 : Subgroup GL2C := cl {R₀ ^ 2, pZ, pZ2}

theorem groupG422_def : groupG422 = cl {R₀ ^ 2, pZ, pZ2} := rfl

@[simp, grind =] theorem groupG422_le_iff : groupG422 ≤ H ↔ R₀ ^ 2 ∈ H ∧ pZ ∈ H ∧ pZ2 ∈ H := cl₃

/-- Monomial subgroup $G(4, 1, 2) = \langle R, F^{Z^2} \rangle$. -/
noncomputable def groupG412 : Subgroup GL2C := cl {R₀, fZ2}

theorem groupG412_def : groupG412 = cl {R₀, fZ2} := rfl

@[simp, grind =] theorem groupG412_le_iff : groupG412 ≤ H ↔ R₀ ∈ H ∧ fZ2 ∈ H := cl₂

/-- Product reflection subgroup $C_3 \times C_3 = \langle Z, \omega Z \rangle$. -/
noncomputable def groupC3Sq : Subgroup GL2C := cl {Z₀, ωZ}

theorem groupC3Sq_def : groupC3Sq = cl {Z₀, ωZ} := rfl

@[simp, grind =] theorem groupC3Sq_le_iff : groupC3Sq ≤ H ↔ Z₀ ∈ H ∧ ωZ ∈ H := cl₂

/-- Conjugate tetrahedral copy $G_4^{(Z^R)} = \langle Z^R, (Z^R)^S \rangle$. -/
noncomputable def groupG4ZR : Subgroup GL2C := cl {zR, zRS}

theorem groupG4ZR_def : groupG4ZR = cl {zR, zRS} := rfl

@[simp, grind =] theorem groupG4ZR_le_iff : groupG4ZR ≤ H ↔ zR ∈ H ∧ zRS ∈ H := cl₂

/-- Conjugate tetrahedral copy $G_6^{(Z^R)} = \langle R^2, Z^R \rangle$. -/
noncomputable def groupG6ZR : Subgroup GL2C := cl {R₀ ^ 2, zR}

theorem groupG6ZR_def : groupG6ZR = cl {R₀ ^ 2, zR} := rfl

@[simp, grind =] theorem groupG6ZR_le_iff : groupG6ZR ≤ H ↔ R₀ ^ 2 ∈ H ∧ zR ∈ H := cl₂
end SubgroupDefs

@[simp] theorem fourierMatrix_mem_groupG9 : F₀ ∈ groupG9 := mem₂₁

@[simp] theorem phaseMatrix_mem_groupG9 : R₀ ∈ groupG9 := mem₂₂

@[simp] theorem fourierMatrix_mem_groupG11 : F₀ ∈ groupG11 := mem₃₁

@[simp] theorem phaseMatrix_mem_groupG11 : R₀ ∈ groupG11 := mem₃₂

@[simp] theorem zaunerMatrix_mem_groupG11 : Z₀ ∈ groupG11 := mem₃₃

@[simp] theorem fourierConjZ_mem_groupG11 : fZ ∈ groupG11 :=
  conj_mem zaunerMatrix_mem_groupG11 fourierMatrix_mem_groupG11

@[simp] theorem fourierConjZSq_mem_groupG11 : fZ2 ∈ groupG11 :=
  conj_mem (pow_mem zaunerMatrix_mem_groupG11 2) fourierMatrix_mem_groupG11

/-- The central scalar $\mathrm{scal}_{\mathbb{C}, \mathbb{C}^2}(\zeta_{24})$ lies in $G_{11}$. -/
@[simp] theorem scalarLinearEquiv_zeta24Unit_mem_groupG11 : scal ζ24 ∈ groupG11 :=
  scalarLinearEquiv_zeta24Unit_eq ▸ mul_mem
    (mul_mem zaunerMatrix_mem_groupG11 (inv_mem fourierMatrix_mem_groupG11))
    (inv_mem phaseMatrix_mem_groupG11)

/-- Alternative presentation $G(4, 2, 2) = \langle R^2, S, S^R \rangle$. -/
theorem groupG422_eq_closure_R2_S_SR : groupG422 = cl {R₀ ^ 2, S₀, sR} := by
  rw [groupG422_def, phaseSqConjZ_eq_shiftConjR, phaseSqConjZSq_eq_shiftReflection]
  congr 1; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Alternative reflection presentation $G_9 = \langle R, F^Z \rangle$. -/
theorem groupG9_eq_closure_R_fourierConjZ : groupG9 = cl {R₀, fZ} := by
  refine le_antisymm (groupG9_le_iff.mpr ⟨?_, mem₂₁⟩) (cl₂.mpr ⟨mem₂₂,
    fourierConjZ_eq_phase_conj_fourier ▸ conj_mem mem₂₂ mem₂₁⟩)
  exact (show F₀ = R₀⁻¹ * fZ * R₀ by rw [fourierConjZ_eq_phase_conj_fourier]; group) ▸
    mul_mem (mul_mem (inv_mem mem₂₁) mem₂₂) mem₂₁

/-- Alternative reflection presentation $C_3 \times C_3 = \langle Z, (\omega Z) Z \rangle$. -/
theorem groupC3Sq_eq_closure_reflections : groupC3Sq = cl {Z₀, ωZ * Z₀} := by
  refine le_antisymm (groupC3Sq_le_iff.mpr ⟨mem₂₁, ?_⟩) (cl₂.mpr ⟨mem₂₁, mul_mem mem₂₂ mem₂₁⟩)
  simpa only [mul_inv_cancel_right] using mul_mem (mem₂₂ (a := Z₀) (b := ωZ * Z₀)) (inv_mem mem₂₁)

local notation "rF" => isReflection_fourierMatrix
local notation "rR" => isReflection_phaseMatrix
local notation "rR2" => isReflection_phaseMatrix_sq
local notation "rZ" => isReflection_zaunerMatrix
local notation "rM" => isReflection_icosahedralMatrix

/-- `groupG4` ($G_4$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG4 : ReflGrp groupG4 := refl₂ rZ isReflection_zaunerConjS

/-- `groupG5` ($G_5$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG5 : ReflGrp groupG5 := refl₂ rZ isReflection_zaunerConjR

/-- `groupG6` ($G_6$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG6 : ReflGrp groupG6 := refl₂ rR2 rZ

/-- `groupG7` ($G_7$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG7 : ReflGrp groupG7 := refl₃ rR2 rZ isReflection_zaunerConjR

/-- `groupG8` ($G_8$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG8 : ReflGrp groupG8 := refl₂ rR isReflection_phaseConjF

/-- `groupG9` ($G_9$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG9 : ReflGrp groupG9 := refl₂ rF rR

/-- `groupG10` ($G_{10}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG10 : ReflGrp groupG10 := refl₂ rR rZ

/-- `groupG11` ($G_{11}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG11 : ReflGrp groupG11 := refl₃ rF rR rZ

/-- `groupG12` ($G_{12}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG12 : ReflGrp groupG12 :=
  refl₃ rF isReflection_fourierConjZ isReflection_fourierConjZSq

/-- `groupG13` ($G_{13}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG13 : ReflGrp groupG13 := refl₃ rF isReflection_fourierConjZ rR2

/-- `groupG14` ($G_{14}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG14 : ReflGrp groupG14 := refl₂ rF rZ

/-- `groupG15` ($G_{15}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG15 : ReflGrp groupG15 := refl₃ rF rR2 rZ

/-- `groupG16` ($G_{16}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG16 : ReflGrp groupG16 := refl₂ rM isReflection_icosahedralConjR2

/-- `groupG17` ($G_{17}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG17 : ReflGrp groupG17 := refl₂ rR2 rM

/-- `groupG18` ($G_{18}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG18 : ReflGrp groupG18 := refl₂ rZ rM

/-- `groupG19` ($G_{19}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG19 : ReflGrp groupG19 := refl₃ rR2 rZ rM

/-- `groupG20` ($G_{20}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG20 : ReflGrp groupG20 := refl₂ rZ isReflection_zaunerConjM

/-- `groupG21` ($G_{21}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG21 : ReflGrp groupG21 := refl₂ rR2 isReflection_zaunerConjM

/-- `groupG22` ($G_{22}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG22 : ReflGrp groupG22 :=
  refl₃ rR2 isReflection_phaseSqConjZ isReflection_phaseSqConjM

/-- `groupG422` ($G(4, 2, 2)$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG422 : ReflGrp groupG422 :=
  refl₃ rR2 isReflection_phaseSqConjZ isReflection_phaseSqConjZSq

/-- `groupG412` ($G(4, 1, 2)$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG412 : ReflGrp groupG412 := refl₂ rR isReflection_fourierConjZSq

/-- `groupC3Sq` ($C_3 \times C_3$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupC3Sq : ReflGrp groupC3Sq :=
  groupC3Sq_eq_closure_reflections ▸ refl₂ rZ isReflection_omegaZaunerMatrix_mul_zaunerMatrix

/-- `groupG4ZR` ($G_4^{(Z^R)}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG4ZR : ReflGrp groupG4ZR :=
  refl₂ isReflection_zaunerConjR isReflection_zaunerConjRS

/-- `groupG6ZR` ($G_6^{(Z^R)}$) is a complex reflection group on $\mathbb{C}^2$. -/
theorem isReflectionGroup_groupG6ZR : ReflGrp groupG6ZR := refl₂ rR2 isReflection_zaunerConjR

/-- Subgroup inclusion $G(2, 1, 2)_{\mathbb{C}} \le G(4, 2, 2)$. -/
theorem dihedralG212_le_groupG422 : dihedralG212 ℂ ≤ groupG422 :=
  dihedralG212_le_iff.mpr
    ⟨phaseSqConjZSq_eq_shiftReflection ▸ mem₃₃, phaseMatrix_sq_eq_modReflection ▸ mem₃₁⟩

private lemma g422_le_of_mem {H : Subgroup GL2C} (hR2 : R₀ ^ 2 ∈ H) (hZ : Z₀ ∈ H) :
    groupG422 ≤ H :=
  groupG422_le_iff.mpr
    ⟨hR2, phaseSqConjZ_def ▸ conj_mem hZ hR2, phaseSqConjZSq_def ▸ conj_mem (pow_mem hZ 2) hR2⟩

/-- Subgroup inclusion $G(4, 2, 2) \le G_6$. -/
theorem groupG422_le_groupG6 : groupG422 ≤ groupG6 := g422_le_of_mem mem₂₁ mem₂₂

/-- Subgroup inclusion $G(4, 2, 2) \le G_7$. -/
theorem groupG422_le_groupG7 : groupG422 ≤ groupG7 := g422_le_of_mem mem₃₁ mem₃₂

/-- Subgroup inclusion $G_5 \le G_7$. -/
theorem groupG5_le_groupG7 : groupG5 ≤ groupG7 := groupG5_le_iff.mpr ⟨mem₃₂, mem₃₃⟩

/-- Subgroup inclusion $G_6 \le G_7$. -/
theorem groupG6_le_groupG7 : groupG6 ≤ groupG7 := groupG6_le_iff.mpr ⟨mem₃₁, mem₃₂⟩

/-- Subgroup inclusion $G_4 \le G_6$. -/
theorem groupG4_le_groupG6 : groupG4 ≤ groupG6 :=
  groupG4_le_iff.mpr
    ⟨mem₂₂, zaunerConjS_def ▸ conj_mem (groupG422_le_groupG6 (phaseSqConjZSq_eq_shiftReflection ▸
      mem₃₃)) mem₂₂⟩

/-- Subgroup inclusion $G_4 \le G_5$. -/
theorem groupG4_le_groupG5 : groupG4 ≤ groupG5 := by
  have hR2 : R₀ ^ 2 = scal (ζ24 ^ 2)⁻¹ * (zR * Z₀) := by
    rw [zaunerConjR_mul_zaunerMatrix, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hcw : S₀ = scal (ζ24 ^ 2)⁻¹ * (Z₀ ^ 2 * (zR * Z₀) * (Z₀ ^ 2)⁻¹) := by
    rw [← phaseSqConjZSq_eq_shiftReflection, phaseSqConjZSq_def, hR2, scal_comm_conj]
  exact groupG4_le_iff.mpr ⟨mem₂₁, zaunerConjS_def.trans
    (hcw ▸ scalarLinearEquiv_mul_conj (ζ24 ^ 2)⁻¹ _ Z₀) ▸
    conj_mem (conj_mem (pow_mem mem₂₁ 2) (mul_mem mem₂₂ mem₂₁)) mem₂₁⟩

/-- Subgroup inclusion $G_9 \le G_{11}$. -/
theorem groupG9_le_groupG11 : groupG9 ≤ groupG11 :=
  groupG9_le_iff.mpr ⟨fourierMatrix_mem_groupG11, phaseMatrix_mem_groupG11⟩

/-- Subgroup inclusion $G_{15} \le G_{11}$. -/
theorem groupG15_le_groupG11 : groupG15 ≤ groupG11 :=
  groupG15_le_iff.mpr
    ⟨fourierMatrix_mem_groupG11, pow_mem phaseMatrix_mem_groupG11 2, zaunerMatrix_mem_groupG11⟩

/-- Subgroup inclusion $G_{10} \le G_{11}$. -/
theorem groupG10_le_groupG11 : groupG10 ≤ groupG11 :=
  groupG10_le_iff.mpr ⟨phaseMatrix_mem_groupG11, zaunerMatrix_mem_groupG11⟩

/-- Subgroup inclusion $G_{14} \le G_{15}$. -/
theorem groupG14_le_groupG15 : groupG14 ≤ groupG15 := groupG14_le_iff.mpr ⟨mem₃₁, mem₃₃⟩

/-- Subgroup inclusion $G_{13} \le G_{15}$. -/
theorem groupG13_le_groupG15 : groupG13 ≤ groupG15 :=
  groupG13_le_iff.mpr ⟨mem₃₁, fourierConjZ_def ▸ conj_mem mem₃₃ mem₃₁, mem₃₂⟩

/-- Subgroup inclusion $G_{13} \le G_9$. -/
theorem groupG13_le_groupG9 : groupG13 ≤ groupG9 :=
  groupG13_le_iff.mpr ⟨mem₂₁, fourierConjZ_eq_phase_conj_fourier ▸ conj_mem mem₂₂ mem₂₁,
    pow_mem mem₂₂ 2⟩

/-- Subgroup inclusion $G_8 \le G_9$. -/
theorem groupG8_le_groupG9 : groupG8 ≤ groupG9 :=
  groupG8_le_iff.mpr ⟨mem₂₂, phaseConjF_def ▸ conj_mem mem₂₁ mem₂₂⟩

/-- Subgroup inclusion $G_8 \le G_{10}$. -/
theorem groupG8_le_groupG10 : groupG8 ≤ groupG10 :=
  groupG8_le_iff.mpr ⟨mem₂₁, phaseConjF_def.trans (congr_arg (fun φ : MulAut GL2C ↦ φ R₀)
    conj_fourierMatrix_eq) ▸ conj_mem (mul_mem (inv_mem mem₂₁) mem₂₂) mem₂₁⟩

/-- Subgroup inclusion $G_7 \le G_{10}$. -/
theorem groupG7_le_groupG10 : groupG7 ≤ groupG10 :=
  groupG7_le_iff.mpr ⟨pow_mem mem₂₁ 2, mem₂₂, zaunerConjR_def ▸ conj_mem mem₂₁ mem₂₂⟩

/-- Subgroup inclusion $G_7 \le G_{15}$. -/
theorem groupG7_le_groupG15 : groupG7 ≤ groupG15 :=
  groupG7_le_iff.mpr ⟨mem₃₂, mem₃₃,
    zaunerConjR_eq_conj ▸ conj_mem (mul_mem mem₃₃ (inv_mem mem₃₁)) mem₃₃⟩

/-- Subgroup inclusion $G_5 \le G_{14}$. -/
theorem groupG5_le_groupG14 : groupG5 ≤ groupG14 :=
  groupG5_le_iff.mpr ⟨mem₂₂, zaunerConjR_eq_conj ▸ conj_mem (mul_mem mem₂₂ (inv_mem mem₂₁)) mem₂₂⟩

/-- Subgroup inclusion $G_{12} \le G_{14}$. -/
theorem groupG12_le_groupG14 : groupG12 ≤ groupG14 :=
  groupG12_le_iff.mpr ⟨mem₂₁, fourierConjZ_def ▸ conj_mem mem₂₂ mem₂₁,
    fourierConjZSq_def ▸ conj_mem (pow_mem mem₂₂ 2) mem₂₁⟩

/-- Subgroup inclusion $G_{12} \le G_{13}$. -/
theorem groupG12_le_groupG13 : groupG12 ≤ groupG13 :=
  groupG12_le_iff.mpr ⟨mem₃₁, mem₃₂, fourierConjZSq_eq_conj ▸ conj_mem (mul_mem mem₃₁ mem₃₃) mem₃₂⟩

/-- Subgroup inclusion $G(4, 2, 2) \le G_8$. -/
theorem groupG422_le_groupG8 : groupG422 ≤ groupG8 := by
  rw [groupG422_eq_closure_R2_S_SR, cl₃]
  have hS : S₀ ∈ groupG8 := phaseConjF_sq_eq_shiftReflection ▸ pow_mem mem₂₂ 2
  exact ⟨pow_mem mem₂₁ 2, hS, shiftConjR_def ▸ conj_mem mem₂₁ hS⟩

/-- Subgroup inclusion $G(4, 2, 2) \le G_{13}$. -/
theorem groupG422_le_groupG13 : groupG422 ≤ groupG13 := by
  rw [groupG422_eq_closure_R2_S_SR, cl₃]
  have hSR : sR = fZ * R₀ ^ 2 * fZ⁻¹ := by
    rw [fourierConjZ_eq_phase_conj_fourier,
      show (R₀ * F₀ * R₀⁻¹) * R₀ ^ 2 * (R₀ * F₀ * R₀⁻¹)⁻¹ = R₀ * (F₀ * R₀ ^ 2 * F₀⁻¹) * R₀⁻¹ by
        group, fourierMatrix_conj_phaseMatrix_sq, shiftConjR_def]
  exact ⟨mem₃₃, fourierMatrix_conj_phaseMatrix_sq ▸ conj_mem mem₃₁ mem₃₃,
    hSR ▸ conj_mem mem₃₂ mem₃₃⟩

/-- Subgroup inclusion $G_7 \le G_{11}$. -/
theorem groupG7_le_groupG11 : groupG7 ≤ groupG11 := groupG7_le_groupG10.trans groupG10_le_groupG11

/-- Subgroup inclusion $G_6 \le G_{11}$. -/
theorem groupG6_le_groupG11 : groupG6 ≤ groupG11 := groupG6_le_groupG7.trans groupG7_le_groupG11

/-- Subgroup inclusion $G_5 \le G_{11}$. -/
theorem groupG5_le_groupG11 : groupG5 ≤ groupG11 := groupG5_le_groupG7.trans groupG7_le_groupG11

/-- Subgroup inclusion $G_4 \le G_{11}$. -/
theorem groupG4_le_groupG11 : groupG4 ≤ groupG11 := groupG4_le_groupG5.trans groupG5_le_groupG11

/-- Subgroup inclusion $G(4, 2, 2) \le G_{11}$. -/
theorem groupG422_le_groupG11 : groupG422 ≤ groupG11 :=
  groupG422_le_groupG7.trans groupG7_le_groupG11

/-- Subgroup inclusion $G_8 \le G_{11}$. -/
theorem groupG8_le_groupG11 : groupG8 ≤ groupG11 := groupG8_le_groupG9.trans groupG9_le_groupG11

/-- Subgroup inclusion $G_{13} \le G_{11}$. -/
theorem groupG13_le_groupG11 : groupG13 ≤ groupG11 :=
  groupG13_le_groupG15.trans groupG15_le_groupG11

/-- Subgroup inclusion $G_{14} \le G_{11}$. -/
theorem groupG14_le_groupG11 : groupG14 ≤ groupG11 :=
  groupG14_le_groupG15.trans groupG15_le_groupG11

/-- Subgroup inclusion $G_{12} \le G_{11}$. -/
theorem groupG12_le_groupG11 : groupG12 ≤ groupG11 :=
  groupG12_le_groupG14.trans groupG14_le_groupG11

/-- Subgroup inclusion $G_{17} \le G_{19}$. -/
theorem groupG17_le_groupG19 : groupG17 ≤ groupG19 := groupG17_le_iff.mpr ⟨mem₃₁, mem₃₃⟩

/-- Subgroup inclusion $G_{18} \le G_{19}$. -/
theorem groupG18_le_groupG19 : groupG18 ≤ groupG19 := groupG18_le_iff.mpr ⟨mem₃₂, mem₃₃⟩

/-- Subgroup inclusion $G_{21} \le G_{19}$. -/
theorem groupG21_le_groupG19 : groupG21 ≤ groupG19 :=
  groupG21_le_iff.mpr ⟨mem₃₁, zaunerConjM_def ▸ conj_mem mem₃₃ mem₃₂⟩

/-- Subgroup inclusion $G_{20} \le G_{18}$. -/
theorem groupG20_le_groupG18 : groupG20 ≤ groupG18 :=
  groupG20_le_iff.mpr ⟨mem₂₁, zaunerConjM_def ▸ conj_mem mem₂₂ mem₂₁⟩

/-- Subgroup inclusion $G_{16} \le G_{17}$. -/
theorem groupG16_le_groupG17 : groupG16 ≤ groupG17 :=
  groupG16_le_iff.mpr ⟨mem₂₂, icosahedralConjR2_def ▸ conj_mem mem₂₁ mem₂₂⟩

private lemma i_pow_five : Complex.I ^ 5 = Complex.I := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, Complex.I_pow_four, one_mul, pow_one]

private lemma i_pow_six : Complex.I ^ 6 = -1 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]

private lemma i_pow_seven : Complex.I ^ 7 = -Complex.I := by
  rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_pow_three]

private lemma i_pow_eight : Complex.I ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, Complex.I_pow_four, one_pow]
local macro "rad5" : tactic => `(tactic| (
  ring_nf
  repeat' first
    | rw [Complex.I_sq] | rw [Complex.I_pow_three] | rw [Complex.I_pow_four]
    | rw [i_pow_five] | rw [i_pow_six] | rw [i_pow_seven] | rw [i_pow_eight]
    | rw [cSqrt3_sq] | rw [cSqrt3_cubed] | rw [cSqrt5_sq]
    | rw [goldenRatio_sq] | rw [goldenRatio_pow_three] | rw [goldenRatio_pow_four]
    | rw [icosahedralSin_sq]
  try (ring_nf; repeat' rw [goldenRatio_sq])
  try ring))
local macro "icos_coord" : tactic => `(tactic| (
  (repeat' first
    | rw [mul_apply_eq_comp] | rw [scalarLinearEquiv_apply] | rw [Pi.smul_apply] | rw [smul_eq_mul]
    | rw [zeta24Unit_pow_two] | rw [modReflection_apply_zero] | rw [modReflection_apply_one]
    | rw [shiftConjR_apply_zero] | rw [shiftConjR_apply_one]
    | rw [zaunerMatrix_apply_zero] | rw [zaunerMatrix_apply_one]
    | rw [icosahedralCore_apply_zero] | rw [icosahedralCore_apply_one]
    | rw [icosahedralCore_inv_apply_zero] | rw [icosahedralCore_inv_apply_one]
    | rw [phaseSqConjMinv_apply_zero] | rw [phaseSqConjMinv_apply_one]) <;> rad5))
/-- Subgroup inclusion $G_{20} \le G_{21}$. -/
theorem groupG20_le_groupG21 : groupG20 ≤ groupG21 := by
  have hsq : Z₀ * A₀ * Z₀ = (A₀ * Z₀ * pMinv) * (Z₀ * pMinv) :=
    LinearEquiv.ext fun _ ↦ fin2_ext (by icos_coord) (by icos_coord)
  have hcore := congr_arg (fun g ↦ g * A₀⁻¹ * zM⁻¹) hsq
  rw [phaseSqConjMinv_def, icosahedralMatrix_inv_conj_eq] at hcore
  have hw : Z₀ = zM * R₀ ^ 2 * zM * R₀ ^ 2 * zM⁻¹ :=
    (by rw [zaunerConjM_def, icosahedralMatrix_conj_eq]; group :
      Z₀ = (Z₀ * A₀ * Z₀) * A₀⁻¹ * zM⁻¹).trans
      (hcore.trans (by rw [zaunerConjM_def, icosahedralMatrix_conj_eq]; group))
  exact groupG20_le_iff.mpr ⟨hw ▸
    mul_mem (mul_mem (mul_mem (mul_mem mem₂₂ mem₂₁) mem₂₂) mem₂₁) (inv_mem mem₂₂), mem₂₂⟩

/-- Subgroup inclusion $G_{22} \le G_{21}$. -/
theorem groupG22_le_groupG21 : groupG22 ≤ groupG21 := by
  have hsq : (A₀ * Z₀ * pMinv) * R₀ ^ 2 = (R₀ ^ 2 * A₀ * Z₀) * pMinv := by
    rw [phaseMatrix_sq_eq_modReflection]
    exact LinearEquiv.ext fun _ ↦ fin2_ext (by icos_coord) (by icos_coord)
  have hcore := congr_arg (fun g ↦ R₀ ^ 2 * zM⁻¹ * g * A₀⁻¹) hsq
  rw [phaseSqConjMinv_def, icosahedralMatrix_inv_conj_eq] at hcore
  have hw : pM = R₀ ^ 2 * zM⁻¹ * R₀ ^ 2 * zM * R₀ ^ 2 :=
    (by rw [← pow_add, phaseMatrix_pow_four, one_mul] : pM = (R₀ ^ 2 * R₀ ^ 2) * pM).trans
      ((by rw [phaseSqConjM_def, icosahedralMatrix_conj_eq, zaunerConjM_def,
        icosahedralMatrix_conj_eq]; group : _ =
        R₀ ^ 2 * zM⁻¹ * ((A₀ * Z₀ * (A₀⁻¹ * R₀ ^ 2 * A₀)) * R₀ ^ 2) * A₀⁻¹).trans
        (hcore.trans (by rw [zaunerConjM_def, icosahedralMatrix_conj_eq]; group)))
  exact groupG22_le_iff.mpr ⟨mem₂₁, phaseSqConjZ_def ▸ conj_mem (groupG20_le_groupG21 mem₂₁) mem₂₁,
    hw ▸ mul_mem (mul_mem (mul_mem (mul_mem mem₂₁ (inv_mem mem₂₂)) mem₂₁) mem₂₂) mem₂₁⟩

/-- Subgroup inclusion $G_{22} \le G_{17}$. -/
theorem groupG22_le_groupG17 : groupG22 ≤ groupG17 := by
  have hsq : (sR * A₀) * A₀ = A₀ * (A₀ * (R₀ ^ 2 * pMinv * R₀ ^ 2)) := by
    rw [phaseMatrix_sq_eq_modReflection]
    exact LinearEquiv.ext fun _ ↦ fin2_ext (by icos_coord) (by icos_coord)
  have hM2 : ∀ x : GL2C, M₀ ^ 2 * x * (M₀ ^ 2)⁻¹ = A₀ * (A₀ * x) * A₀⁻¹ * A₀⁻¹ := fun x ↦
    (by rw [sq, mul_inv_rev]; group : _ = M₀ * (M₀ * x * M₀⁻¹) * M₀⁻¹).trans
      (by rw [icosahedralMatrix_conj_eq, icosahedralMatrix_conj_eq]; group)
  have hw : pZ = M₀ ^ 2 * (R₀ ^ 2 * (M₀⁻¹ * R₀ ^ 2 * M₀) * R₀ ^ 2) * (M₀ ^ 2)⁻¹ := by
    rw [hM2, ← phaseSqConjMinv_def, ← hsq, phaseSqConjZ_eq_shiftConjR]; group
  exact groupG22_le_iff.mpr ⟨mem₂₁, hw ▸ conj_mem (pow_mem mem₂₂ 2)
    (mul_mem (mul_mem mem₂₁ (mul_mem (mul_mem (inv_mem mem₂₂) mem₂₁) mem₂₂)) mem₂₁),
    phaseSqConjM_def ▸ conj_mem mem₂₂ mem₂₁⟩

/-- Subgroup inclusion $G_{16} \le G_{18}$. -/
theorem groupG16_le_groupG18 : groupG16 ≤ groupG18 := by
  have hsq : (R₀ ^ 2 * A₀ * (R₀ ^ 2)⁻¹) * A₀ = (A₀ * (Z₀ * Z₀)) * (A₀ * Z₀) := by
    rw [phaseMatrix_sq_eq_modReflection, modReflection_inv]
    exact LinearEquiv.ext fun _ ↦ fin2_ext (by icos_coord) (by icos_coord)
  have h1 : mR2 = scal uIcos * (R₀ ^ 2 * A₀ * (R₀ ^ 2)⁻¹) := by
    rw [icosahedralConjR2_def, icosahedralMatrix_def, scal_comm_conj]
  have h2 : M₀ * Z₀ ^ 2 * M₀ * Z₀ * M₀⁻¹ = scal uIcos * ((A₀ * (Z₀ * Z₀)) * (A₀ * Z₀) * A₀⁻¹) := by
    rw [show M₀ * Z₀ ^ 2 * M₀ * Z₀ * M₀⁻¹ = M₀ * (Z₀ ^ 2 * M₀ * Z₀) * M₀⁻¹ by group,
      icosahedralMatrix_conj_eq, icosahedralMatrix_def,
      show A₀ * (Z₀ ^ 2 * (scal uIcos * A₀) * Z₀) * A₀⁻¹ =
        (A₀ * Z₀ ^ 2) * (scal uIcos * A₀) * (Z₀ * A₀⁻¹) by group, scal_comm_conj, sq]; group
  have hw : mR2 = M₀ * Z₀ ^ 2 * M₀ * Z₀ * M₀⁻¹ := by rw [h1, h2, ← hsq]; group
  exact groupG16_le_iff.mpr ⟨mem₂₂,
    hw ▸ mul_mem (mul_mem (mul_mem (mul_mem mem₂₂ (pow_mem mem₂₁ 2)) mem₂₂) mem₂₁) (inv_mem mem₂₂)⟩

/-- Subgroup inclusion $G_{16} \le G_{19}$. -/
theorem groupG16_le_groupG19 : groupG16 ≤ groupG19 :=
  groupG16_le_groupG18.trans groupG18_le_groupG19

/-- Subgroup inclusion $G_{20} \le G_{19}$. -/
theorem groupG20_le_groupG19 : groupG20 ≤ groupG19 :=
  groupG20_le_groupG18.trans groupG18_le_groupG19

/-- Subgroup inclusion $G_{22} \le G_{19}$. -/
theorem groupG22_le_groupG19 : groupG22 ≤ groupG19 :=
  groupG22_le_groupG21.trans groupG21_le_groupG19

/-- Cross-family subgroup inclusion $G_5 \le G_{20}$. -/
theorem groupG5_le_groupG20 : groupG5 ≤ groupG20 := by
  have hsq : (zR * Z₀) * (A₀ * Z₀) = Z₀ * (A₀ * Z₀ * A₀⁻¹) * (Z₀ * A₀) := by
    rw [zaunerConjR_mul_zaunerMatrix, phaseMatrix_sq_eq_modReflection]
    exact LinearEquiv.ext fun _ ↦ fin2_ext (by icos_coord) (by icos_coord)
  have hcore := congr_arg (fun g ↦ g * A₀⁻¹ * zM⁻¹ * Z₀⁻¹) hsq
  have hw : zR = Z₀ * zM * Z₀ * zM⁻¹ * Z₀⁻¹ :=
    (by rw [zaunerConjM_def, icosahedralMatrix_conj_eq]; group :
      zR = ((zR * Z₀) * (A₀ * Z₀)) * A₀⁻¹ * zM⁻¹ * Z₀⁻¹).trans
      (hcore.trans (by rw [zaunerConjM_def, icosahedralMatrix_conj_eq]; group))
  exact groupG5_le_iff.mpr ⟨mem₂₁, hw ▸
    mul_mem (mul_mem (mul_mem (mul_mem mem₂₁ mem₂₂) mem₂₁) (inv_mem mem₂₂)) (inv_mem mem₂₁)⟩

/-- Cross-family subgroup inclusion $G_7 \le G_{21}$. -/
theorem groupG7_le_groupG21 : groupG7 ≤ groupG21 :=
  groupG7_le_iff.mpr ⟨mem₂₁, groupG20_le_groupG21 mem₂₁,
    groupG20_le_groupG21 (groupG5_le_groupG20 mem₂₂)⟩

/-- Cross-family subgroup inclusion $G_7 \le G_{19}$. -/
theorem groupG7_le_groupG19 : groupG7 ≤ groupG19 := groupG7_le_groupG21.trans groupG21_le_groupG19

/-- Cross-family intersection inclusion $G_7 \le G_{11} \cap G_{19}$. -/
theorem groupG7_le_groupG11_inf_groupG19 : groupG7 ≤ groupG11 ⊓ groupG19 :=
  le_inf groupG7_le_groupG11 groupG7_le_groupG19

/-- Every element of `groupG11` ($G_{11}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG11 {g : GL2C} (hg : g ∈ groupG11) : g.IsUnitary :=
  isUnitary_of_mem_closure (by rintro _ (rfl | rfl | rfl); exacts [isUnitary_fourierMatrix,
    isUnitary_phaseMatrix, isUnitary_zaunerMatrix]) hg

/-- Every element of `groupG19` ($G_{19}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG19 {g : GL2C} (hg : g ∈ groupG19) : g.IsUnitary :=
  isUnitary_of_mem_closure (by
    rintro _ (rfl | rfl | rfl)
    · exact sq R₀ ▸ isUnitary_phaseMatrix.mul isUnitary_phaseMatrix
    · exact isUnitary_zaunerMatrix
    · exact isUnitary_icosahedralMatrix) hg

/-- Every element of `groupG422` ($G(4, 2, 2)$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG422 {g : GL2C} (hg : g ∈ groupG422) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG422_le_groupG11 hg)

/-- Every element of `groupG4` ($G_4$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG4 {g : GL2C} (hg : g ∈ groupG4) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG4_le_groupG11 hg)

/-- Every element of `groupG5` ($G_5$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG5 {g : GL2C} (hg : g ∈ groupG5) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG5_le_groupG11 hg)

/-- Every element of `groupG6` ($G_6$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG6 {g : GL2C} (hg : g ∈ groupG6) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG6_le_groupG11 hg)

/-- Every element of `groupG7` ($G_7$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG7 {g : GL2C} (hg : g ∈ groupG7) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG7_le_groupG11 hg)

/-- Every element of `groupG8` ($G_8$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG8 {g : GL2C} (hg : g ∈ groupG8) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG8_le_groupG11 hg)

/-- Every element of `groupG9` ($G_9$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG9 {g : GL2C} (hg : g ∈ groupG9) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG9_le_groupG11 hg)

/-- Every element of `groupG10` ($G_{10}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG10 {g : GL2C} (hg : g ∈ groupG10) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG10_le_groupG11 hg)

/-- Every element of `groupG12` ($G_{12}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG12 {g : GL2C} (hg : g ∈ groupG12) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG12_le_groupG11 hg)

/-- Every element of `groupG13` ($G_{13}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG13 {g : GL2C} (hg : g ∈ groupG13) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG13_le_groupG11 hg)

/-- Every element of `groupG14` ($G_{14}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG14 {g : GL2C} (hg : g ∈ groupG14) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG14_le_groupG11 hg)

/-- Every element of `groupG15` ($G_{15}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG15 {g : GL2C} (hg : g ∈ groupG15) : g.IsUnitary :=
  isUnitary_of_mem_groupG11 (groupG15_le_groupG11 hg)

/-- Every element of `groupG16` ($G_{16}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG16 {g : GL2C} (hg : g ∈ groupG16) : g.IsUnitary :=
  isUnitary_of_mem_groupG19 (groupG16_le_groupG19 hg)

/-- Every element of `groupG17` ($G_{17}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG17 {g : GL2C} (hg : g ∈ groupG17) : g.IsUnitary :=
  isUnitary_of_mem_groupG19 (groupG17_le_groupG19 hg)

/-- Every element of `groupG18` ($G_{18}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG18 {g : GL2C} (hg : g ∈ groupG18) : g.IsUnitary :=
  isUnitary_of_mem_groupG19 (groupG18_le_groupG19 hg)

/-- Every element of `groupG20` ($G_{20}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG20 {g : GL2C} (hg : g ∈ groupG20) : g.IsUnitary :=
  isUnitary_of_mem_groupG19 (groupG20_le_groupG19 hg)

/-- Every element of `groupG21` ($G_{21}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG21 {g : GL2C} (hg : g ∈ groupG21) : g.IsUnitary :=
  isUnitary_of_mem_groupG19 (groupG21_le_groupG19 hg)

/-- Every element of `groupG22` ($G_{22}$) is unitary on $\mathbb{C}^2$. -/
theorem isUnitary_of_mem_groupG22 {g : GL2C} (hg : g ∈ groupG22) : g.IsUnitary :=
  isUnitary_of_mem_groupG19 (groupG22_le_groupG19 hg)

private lemma bot_of_phaseSq_shiftConjR {G : Subgroup GL2C}
    (hR2 : R₀ ^ 2 ∈ G) (hSR : sR ∈ G) : FixBot G := by
  rw [eq_bot_iff]; intro x hx
  have h1 : -x 1 = x 1 := by
    have := congr_fun (Subgroup.mem_fixedSubmodule_iff.mp hx _ hR2) 1
    rwa [phaseMatrix_sq_eq_modReflection, modReflection_apply_one] at this
  have h0 : Complex.I * x 1 = x 0 := by
    simpa only [shiftConjR_apply_zero] using
      congr_fun (Subgroup.mem_fixedSubmodule_iff.mp hx _ hSR) 0
  have hx1 : x 1 = 0 := by linear_combination -h1 / 2
  have hx0 : x 0 = 0 := by linear_combination -h0 + Complex.I * hx1
  exact (Submodule.mem_bot ℂ).mpr (fin2_ext hx0 hx1)

private lemma bot_of_le {H G : Subgroup GL2C} (hHG : H ≤ G) (hH : FixBot H) : FixBot G :=
  eq_bot_iff.mpr (hH ▸ Subgroup.fixedSubmodule_anti hHG)

/-- The imprimitive subgroup $G(4, 2, 2)$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG422_eq_bot : FixBot groupG422 :=
  bot_of_phaseSq_shiftConjR mem₃₁ (phaseSqConjZ_eq_shiftConjR ▸ mem₃₂)

/-- The tetrahedral subgroup $G_4$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG4_eq_bot : FixBot groupG4 := by
  rw [eq_bot_iff]; intro x hx
  have hZ := Subgroup.mem_fixedSubmodule_iff.mp hx Z₀ mem₂₁
  have hZS := Subgroup.mem_fixedSubmodule_iff.mp hx zS mem₂₂
  have hZ0 := congr_fun hZ 0; have hZ1 := congr_fun hZ 1
  have hZS0 := congr_fun hZS 0; have hZS1 := congr_fun hZS 1
  rw [zaunerConjS_def] at hZS0 hZS1
  simp only [shiftReflection_inv, mul_apply_eq_comp, shiftReflection_apply_zero,
    shiftReflection_apply_one, zaunerMatrix_apply_zero, zaunerMatrix_apply_one] at hZ0 hZ1 hZS0 hZS1
  have hx0 : x 0 = 0 := by linear_combination (hZS1 - hZ0 - hZ1 - hZS0) / 2
  have hx1 : x 1 = 0 := by linear_combination (hZ0 - hZS1 - hZ1 - hZS0) / 2
  exact (Submodule.mem_bot ℂ).mpr (fin2_ext hx0 hx1)

private lemma g4_bot {G : Subgroup GL2C} (h : groupG4 ≤ G) : FixBot G :=
  bot_of_le h fixedSubmodule_groupG4_eq_bot

private lemma g422_bot {G : Subgroup GL2C} (h : groupG422 ≤ G) : FixBot G :=
  bot_of_le h fixedSubmodule_groupG422_eq_bot

/-- The tetrahedral subgroup $G_5$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG5_eq_bot : FixBot groupG5 := g4_bot groupG4_le_groupG5

/-- The tetrahedral subgroup $G_6$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG6_eq_bot : FixBot groupG6 := g4_bot groupG4_le_groupG6

/-- The tetrahedral subgroup $G_7$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG7_eq_bot : FixBot groupG7 :=
  bot_of_le groupG6_le_groupG7 fixedSubmodule_groupG6_eq_bot

private lemma g7_bot {G : Subgroup GL2C} (h : groupG7 ≤ G) : FixBot G :=
  bot_of_le h fixedSubmodule_groupG7_eq_bot

/-- The octahedral subgroup $G_8$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG8_eq_bot : FixBot groupG8 := g422_bot groupG422_le_groupG8

/-- The octahedral subgroup $G_9$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG9_eq_bot : FixBot groupG9 :=
  bot_of_le groupG8_le_groupG9 fixedSubmodule_groupG8_eq_bot

/-- The octahedral subgroup $G_{10}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG10_eq_bot : FixBot groupG10 := g7_bot groupG7_le_groupG10

/-- The octahedral subgroup $G_{11}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG11_eq_bot : FixBot groupG11 := g7_bot groupG7_le_groupG11

/-- The octahedral subgroup $G_{12}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG12_eq_bot : FixBot groupG12 := by
  rw [eq_bot_iff]; intro x hx
  have hF1 := congr_fun (Subgroup.mem_fixedSubmodule_iff.mp hx F₀ mem₃₁) 1
  have hFZ0 := congr_fun (Subgroup.mem_fixedSubmodule_iff.mp hx fZ mem₃₂) 0
  have hFZ2_0 := congr_fun (Subgroup.mem_fixedSubmodule_iff.mp hx fZ2 mem₃₃) 0
  rw [fourierMatrix_apply_one] at hF1; rw [fourierConjZ_apply_zero] at hFZ0
  rw [fourierConjZSq_apply_zero] at hFZ2_0
  have hx1 : x 1 = 0 := by linear_combination hFZ0 - hFZ2_0 - hF1
  have hx0 : x 0 = 0 := by linear_combination -hFZ2_0 + cSqrt2⁻¹ * (1 + Complex.I) * hx1
  exact (Submodule.mem_bot ℂ).mpr (fin2_ext hx0 hx1)

/-- The octahedral subgroup $G_{13}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG13_eq_bot : FixBot groupG13 := g422_bot groupG422_le_groupG13

/-- The octahedral subgroup $G_{14}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG14_eq_bot : FixBot groupG14 :=
  bot_of_le groupG5_le_groupG14 fixedSubmodule_groupG5_eq_bot

/-- The octahedral subgroup $G_{15}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG15_eq_bot : FixBot groupG15 := g7_bot groupG7_le_groupG15

/-- The icosahedral subgroup $G_{16}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG16_eq_bot : FixBot groupG16 := by
  rw [eq_bot_iff]; intro x hx
  have hM := Subgroup.mem_fixedSubmodule_iff.mp hx M₀ mem₂₁
  have hMR2 := Subgroup.mem_fixedSubmodule_iff.mp hx mR2 mem₂₂
  have hM0 := congr_fun hM 0; have hM1 := congr_fun hM 1
  have hMR2_0 := congr_fun hMR2 0; have hMR2_1 := congr_fun hMR2 1
  rw [icosahedralMatrix_apply_zero] at hM0; rw [icosahedralMatrix_apply_one] at hM1
  rw [icosahedralConjR2_apply_zero] at hMR2_0; rw [icosahedralConjR2_apply_one] at hMR2_1
  have hτ : (1 - τ) * λIcos ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm goldenRatio_ne_one)) icosahedralScale_ne_zero
  have h1 : (1 - τ) * λIcos * x 1 = 0 := by linear_combination (hM0 - hMR2_0) / 2
  have h0 : (1 - τ) * λIcos * x 0 = 0 := by linear_combination (hMR2_1 - hM1) / 2
  exact (Submodule.mem_bot ℂ).mpr
    (fin2_ext ((mul_eq_zero.mp h0).resolve_left hτ) ((mul_eq_zero.mp h1).resolve_left hτ))

/-- The icosahedral subgroup $G_{22}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG22_eq_bot : FixBot groupG22 :=
  bot_of_phaseSq_shiftConjR mem₃₁ (phaseSqConjZ_eq_shiftConjR ▸ mem₃₂)

/-- The icosahedral subgroup $G_{17}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG17_eq_bot : FixBot groupG17 :=
  bot_of_le groupG22_le_groupG17 fixedSubmodule_groupG22_eq_bot

/-- The icosahedral subgroup $G_{20}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG20_eq_bot : FixBot groupG20 :=
  bot_of_le groupG5_le_groupG20 fixedSubmodule_groupG5_eq_bot

/-- The icosahedral subgroup $G_{18}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG18_eq_bot : FixBot groupG18 :=
  bot_of_le groupG20_le_groupG18 fixedSubmodule_groupG20_eq_bot

/-- The icosahedral subgroup $G_{21}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG21_eq_bot : FixBot groupG21 := g7_bot groupG7_le_groupG21

/-- The icosahedral subgroup $G_{19}$ has trivial pointwise fixed submodule. -/
@[simp] theorem fixedSubmodule_groupG19_eq_bot : FixBot groupG19 := g7_bot groupG7_le_groupG19

/-- Any subgroup $G \le \mathrm{GL}_K(K^2)$ with $V^G = \bot$ has reflection rank $2$. -/
theorem reflectionRank_eq_two_of_fixedSubmodule_eq_bot {K : Type*} [DivisionRing K]
    {G : Subgroup ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K))} (hG : G.fixedSubmodule = ⊥) :
    G.reflectionRank = 2 := by
  rw [Subgroup.reflectionRank_eq_sub, hG, finrank_bot, Nat.sub_zero, Module.finrank_fin_fun]

/-- `groupG422` ($G(4, 2, 2)$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG422 : groupG422.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG422_eq_bot

/-- `groupG4` ($G_4$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG4 : groupG4.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG4_eq_bot

/-- `groupG5` ($G_5$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG5 : groupG5.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG5_eq_bot

/-- `groupG6` ($G_6$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG6 : groupG6.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG6_eq_bot

/-- `groupG7` ($G_7$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG7 : groupG7.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG7_eq_bot

/-- `groupG8` ($G_8$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG8 : groupG8.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG8_eq_bot

/-- `groupG9` ($G_9$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG9 : groupG9.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG9_eq_bot

/-- `groupG10` ($G_{10}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG10 : groupG10.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG10_eq_bot

/-- `groupG11` ($G_{11}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG11 : groupG11.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG11_eq_bot

/-- `groupG12` ($G_{12}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG12 : groupG12.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG12_eq_bot

/-- `groupG13` ($G_{13}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG13 : groupG13.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG13_eq_bot

/-- `groupG14` ($G_{14}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG14 : groupG14.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG14_eq_bot

/-- `groupG15` ($G_{15}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG15 : groupG15.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG15_eq_bot

/-- `groupG16` ($G_{16}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG16 : groupG16.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG16_eq_bot

/-- `groupG17` ($G_{17}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG17 : groupG17.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG17_eq_bot

/-- `groupG18` ($G_{18}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG18 : groupG18.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG18_eq_bot

/-- `groupG19` ($G_{19}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG19 : groupG19.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG19_eq_bot

/-- `groupG20` ($G_{20}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG20 : groupG20.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG20_eq_bot

/-- `groupG21` ($G_{21}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG21 : groupG21.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG21_eq_bot

/-- `groupG22` ($G_{22}$) has reflection rank $2$ on $\mathbb{C}^2$. -/
@[simp] theorem reflectionRank_groupG22 : groupG22.reflectionRank = 2 :=
  reflectionRank_eq_two_of_fixedSubmodule_eq_bot fixedSubmodule_groupG22_eq_bot
end ComplexReflectionGroup
end
