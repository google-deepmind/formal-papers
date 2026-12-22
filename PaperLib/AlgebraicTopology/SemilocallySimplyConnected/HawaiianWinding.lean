module

public import PaperLib.AlgebraicTopology.FundamentalGroup.Cone
public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.HawaiianEarring
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

import TauCeti.AlgebraicTopology.UniversalCover.SemilocallySimplyConnected

/-!
# Infinite-Product Winding, Uncountability of $\pi_1(\mathbb{H}, 0)$, and Universal-Cover Failure

This module establishes the algebraic-topological invariants and universal-cover obstructions of
the Hawaiian earring `TauCeti.HawaiianEarring` ($\mathbb{H} \subseteq \mathbb{C}$): surjective
petal winding homomorphisms $w_n \colon \pi_1(\mathbb{H}, 0) \to \mathbb{Z}$, failure of
semilocal simple connectivity at $0 \in \mathbb{H}$ and non-existence of any simply connected
covering space, the infinite-product winding homomorphism
$\Phi \colon \pi_1(\mathbb{H}, 0) \to \prod_{n \in \mathbb{N}} \mathbb{Z}$ and its
abelianization factorization, infinite-concatenation dyadic subset loops $\ell_S$
($S \subseteq \mathbb{N}$), uncountability of $\pi_1(\mathbb{H}, 0)$ and
$\pi_1(\mathbb{H}, 0)^{\mathrm{ab}}$, and the closed topological embedding of $\mathbb{H}$ into
its contractible semilocally simply connected cone $C\mathbb{H}$.

## Main declarations

* `TauCeti.HawaiianEarring.petalWindingHom`, `TauCeti.HawaiianEarring.petalWinding`,
  `TauCeti.HawaiianEarring.productWindingHom`, `TauCeti.HawaiianEarring.abelianizationWindingHom`,
  `TauCeti.HawaiianEarring.subsetLoop`: petal and infinite-product winding homomorphisms and
  infinite-concatenation subset loops $\ell_S$ ($S \subseteq \mathbb{N}$).
* `TauCeti.HawaiianEarring.not_semilocallySimplyConnectedAt_zero`,
  `TauCeti.HawaiianEarring.not_semilocallySimplyConnectedSpace`,
  `TauCeti.HawaiianEarring.not_exists_isCoveringMap_and_simplyConnectedSpace`,
  `TauCeti.HawaiianEarring.not_countable_fundamentalGroup`,
  `TauCeti.HawaiianEarring.not_countable_abelianization_fundamentalGroup`: failure of semilocal
  simple connectivity, non-existence of a universal cover, and uncountability of $\pi_1$ and
  $\pi_1^{\mathrm{ab}}$.
* `TauCeti.TopCone.isClosedEmbedding_incl`,
  `TauCeti.HawaiianEarring.isClosedEmbedding_topCone_incl`,
  `TauCeti.HawaiianEarring.topCone_contractible_semilocallySimplyConnected_contrast`: closed base
  embedding into the contractible semilocally simply connected cone.
-/

public section

noncomputable section

open Filter Function Set Topology unitInterval

namespace TauCeti

namespace HawaiianEarring

/-! ### Part 4: Petal Winding Homomorphisms and Failure of Semilocal Simple Connectivity -/

/-- The $n$-th **petal winding homomorphism** $w_n \colon \pi_1(\mathbb{H}, 0) \to*
\mathrm{Multiplicative}\,\mathbb{Z}$, obtained by composing $(\rho_n)_*$ with
`Circle.fundamentalGroupMulEquiv 1`. -/
def petalWindingHom (n : ℕ) : FundamentalGroup HawaiianEarring 0 →* Multiplicative ℤ :=
  (Circle.fundamentalGroupMulEquiv 1).toMonoidHom.comp
    (FundamentalGroup.mapOfEq (pinchRetract n) (pinchRetract_zero n))

/-- Defining formula for `HawaiianEarring.petalWindingHom`. -/
theorem petalWindingHom_def (n : ℕ) :
    petalWindingHom n = (Circle.fundamentalGroupMulEquiv 1).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (pinchRetract n) (pinchRetract_zero n)) := (rfl)

/-- Additive integer winding number $w_n(g) \in \mathbb{Z}$ of $g \in \pi_1(\mathbb{H}, 0)$ around
the $n$-th petal circle $C_n$. -/
def petalWinding (n : ℕ) (g : FundamentalGroup HawaiianEarring 0) : ℤ := (petalWindingHom n g).toAdd

/-- Defining formula for `HawaiianEarring.petalWinding`. -/
theorem petalWinding_def (n : ℕ) (g : FundamentalGroup HawaiianEarring 0) :
    petalWinding n g = (petalWindingHom n g).toAdd := (rfl)

/-- The petal winding number of the trivial loop class is `0`. -/
@[simp, grind =] theorem petalWinding_one (n : ℕ) : petalWinding n 1 = 0 := by
  simp [petalWinding_def]

/-- The petal winding number converts products in $\pi_1(\mathbb{H}, 0)$ into sums in $\mathbb{Z}$.
-/
@[simp, grind =] theorem petalWinding_mul (n : ℕ) (g h : FundamentalGroup HawaiianEarring 0) :
    petalWinding n (g * h) = petalWinding n g + petalWinding n h := by
  simp [petalWinding_def, map_mul, toAdd_mul]

/-- The petal winding number negates on inverses in $\pi_1(\mathbb{H}, 0)$. -/
@[simp, grind =] theorem petalWinding_inv (n : ℕ) (g : FundamentalGroup HawaiianEarring 0) :
    petalWinding n g⁻¹ = -petalWinding n g := by simp [petalWinding_def, map_inv, toAdd_inv]

/-- On the class of any loop $\gamma$ based at $0 \in \mathbb{H}$, `petalWindingHom n` computes
`Circle.degree (γ.map (pinchRetract n).continuous)`. -/
theorem petalWindingHom_fromPath (n : ℕ) (γ : Path (0 : HawaiianEarring) 0) :
    petalWindingHom n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (Circle.degree (γ.map (pinchRetract n).continuous)) := by
  let γ₁ : Path (1 : Circle) 1 := (γ.map (pinchRetract n).continuous).cast
    (pinchRetract_zero n).symm (pinchRetract_zero n).symm
  have hclass : FundamentalGroup.mapOfEq (pinchRetract n) (pinchRetract_zero n)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) := by
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
  rw [petalWindingHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hclass,
    Circle.fundamentalGroupMulEquiv_fromPath]
  exact congrArg Multiplicative.ofAdd (Circle.degree_congr γ₁ _ fun _ ↦ rfl)

/-- Additive version of `petalWindingHom_fromPath`. -/
theorem petalWinding_fromPath (n : ℕ) (γ : Path (0 : HawaiianEarring) 0) :
    petalWinding n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Circle.degree (γ.map (pinchRetract n).continuous) := by
  rw [petalWinding_def, petalWindingHom_fromPath, toAdd_ofAdd]

/-- Kronecker-delta evaluation of `petalWindingHom n` on the fundamental petal loops `petalLoop m`.
-/
theorem petalWindingHom_petalLoop (m n : ℕ) :
    petalWindingHom n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop m))) =
      if m = n then Multiplicative.ofAdd 1 else 1 := by
  rw [petalWindingHom_fromPath]; split_ifs with hmn
  · subst hmn; rw [Circle.degree_congr _ Circle.expLoop (fun t ↦ by simp), Circle.degree_expLoop]
  · rw [Circle.degree_congr _ (Path.refl (1 : Circle))
      (fun t ↦ pinchRetract_petalLoop_of_ne hmn t), Circle.degree_refl, ofAdd_zero]

/-- Evaluating `petalWindingHom n` on the matching fundamental petal loop `petalLoop n` gives
`Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem petalWindingHom_petalLoop_self (n : ℕ) :
    petalWindingHom n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop n))) =
      Multiplicative.ofAdd 1 := by simp [petalWindingHom_petalLoop]

/-- Evaluating `petalWindingHom n` on a distinct fundamental petal loop `petalLoop m` ($m \ne n$)
gives `1`. -/
theorem petalWindingHom_petalLoop_of_ne {m n : ℕ} (hmn : m ≠ n) :
    petalWindingHom n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop m))) =
      1 := by simp [petalWindingHom_petalLoop, hmn]

/-- Additive Kronecker-delta evaluation of `petalWinding n` on `petalLoop m`. -/
theorem petalWinding_petalLoop (m n : ℕ) :
    petalWinding n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop m))) =
      if m = n then 1 else 0 := by
  rw [petalWinding_def, petalWindingHom_petalLoop]; split_ifs <;> rfl

/-- Evaluating `petalWinding n` on the matching fundamental petal loop `petalLoop n` gives `1`. -/
@[simp, grind =] theorem petalWinding_petalLoop_self (n : ℕ) :
    petalWinding n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop n))) = 1 := by
  simp [petalWinding_petalLoop]

/-- Evaluating `petalWinding n` on a distinct fundamental petal loop `petalLoop m` ($m \ne n$)
gives `0`. -/
theorem petalWinding_petalLoop_of_ne {m n : ℕ} (hmn : m ≠ n) :
    petalWinding n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop m))) = 0 := by
  simp [petalWinding_petalLoop, hmn]

/-- Every petal winding homomorphism $w_n \colon \pi_1(\mathbb{H}, 0) \to*
\mathrm{Multiplicative}\,\mathbb{Z}$ is surjective. -/
theorem surjective_petalWindingHom (n : ℕ) : Surjective (petalWindingHom n) := fun k ↦
  ⟨(FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop n))) ^ k.toAdd, by
    rw [map_zpow, petalWindingHom_petalLoop_self, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
      ofAdd_toAdd]⟩

/-- Every additive petal winding map `petalWinding n` is surjective onto $\mathbb{Z}$. -/
theorem surjective_petalWinding (n : ℕ) : Surjective (petalWinding n) :=
  Multiplicative.toAdd.surjective.comp (surjective_petalWindingHom n)

/-- Every fundamental petal loop $\ell_n$ represents a non-identity element in
$\pi_1(\mathbb{H}, 0)$. -/
theorem fromPath_petalLoop_ne_one (n : ℕ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop n)) ≠ 1 := fun h ↦ by
  have := congrArg (petalWinding n) h; simp at this

/-- No fundamental petal loop $\ell_n$ is null-homotopic in `HawaiianEarring`. -/
theorem not_homotopic_petalLoop_refl (n : ℕ) :
    ¬ (petalLoop n).Homotopic (Path.refl 0) := fun h ↦
  fromPath_petalLoop_ne_one n <|
    by rw [FundamentalGroup.one_def, Path.Homotopic.Quotient.eq.mpr h]; rfl

/-- Distinct petal loops $\ell_m$ and $\ell_n$ ($m \ne n$) represent distinct homotopy classes in
$\pi_1(\mathbb{H}, 0)$. -/
theorem fromPath_petalLoop_ne_of_ne {m n : ℕ} (hmn : m ≠ n) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop m)) ≠
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (petalLoop n)) := fun h ↦ by
  have := congrArg (petalWinding n) h
  rw [petalWinding_petalLoop_of_ne hmn, petalWinding_petalLoop_self] at this
  exact zero_ne_one this

/-- `HawaiianEarring` is **not** semilocally simply connected at its origin $0$. -/
theorem not_semilocallySimplyConnectedAt_zero :
    ¬ SemilocallySimplyConnectedAt (0 : HawaiianEarring) := by
  intro hslsc
  obtain ⟨U, hU, hloops⟩ := semilocallySimplyConnectedAt_def.mp hslsc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hdiam : 2 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).mp hn; nlinarith
  refine not_homotopic_petalLoop_refl n (hloops (petalLoop n) ?_)
  rintro _ ⟨t, rfl⟩; refine hball ?_
  rw [Metric.mem_ball, Subtype.dist_eq, coe_zero, dist_zero_right]
  exact (norm_le_of_mem_hawaiianPetalSet (petalLoop_mem_hawaiianPetalSet n t)).trans_lt hdiam

/-- `HawaiianEarring` is **not** a semilocally simply connected space. -/
theorem not_semilocallySimplyConnectedSpace :
    ¬ TauCeti.SemilocallySimplyConnectedSpace HawaiianEarring :=
  fun h ↦ not_semilocallySimplyConnectedAt_zero (h.semilocallySimplyConnectedAt 0)

/-- `HawaiianEarring` is **not** locally simply connected at its origin $0$. -/
theorem not_locallySimplyConnectedAt_zero :
    ¬ LocallySimplyConnectedAt (0 : HawaiianEarring) :=
  fun h ↦ not_semilocallySimplyConnectedAt_zero h.semilocallySimplyConnectedAt

/-- `HawaiianEarring` is **not** locally simply connected on `Set.univ`. -/
theorem not_locallySimplyConnectedOn_univ :
    ¬ LocallySimplyConnectedOn (Set.univ : Set HawaiianEarring) :=
  fun h ↦ not_locallySimplyConnectedAt_zero (h.at (Set.mem_univ 0))

/-- `HawaiianEarring` admits **no** simply connected covering space. -/
theorem not_exists_isCoveringMap_and_simplyConnectedSpace :
    ¬ ∃ (E : Type) (_ : TopologicalSpace E) (p : E → HawaiianEarring),
      IsCoveringMap p ∧ SimplyConnectedSpace E := by
  rw [← TauCeti.semilocallySimplyConnectedSpace_iff_exists_isCoveringMap_and_simplyConnectedSpace]
  exact not_semilocallySimplyConnectedSpace

/-! ### Part 5: Infinite-Product Winding, Infinite-Concatenation Subset Loops, and Uncountability -/

/-- The **infinite-product winding homomorphism**
$\Phi \colon \pi_1(\mathbb{H}, 0) \to* \prod_{n \in \mathbb{N}} \mathrm{Multiplicative}\,\mathbb{Z}$
sending $g$ to $(w_n(g))_{n \in \mathbb{N}}$. -/
def productWindingHom : FundamentalGroup HawaiianEarring 0 →* (ℕ → Multiplicative ℤ) :=
  MonoidHom.pi petalWindingHom

/-- Defining formula for `HawaiianEarring.productWindingHom`. -/
theorem productWindingHom_def : productWindingHom = MonoidHom.pi petalWindingHom := (rfl)

/-- Coordinate evaluation of `HawaiianEarring.productWindingHom` at index `n`. -/
@[simp, grind =] theorem productWindingHom_apply (g : FundamentalGroup HawaiianEarring 0) (n : ℕ) :
    productWindingHom g n = petalWindingHom n g := (rfl)

/-- Factorization $\overline{\Phi} \colon \pi_1(\mathbb{H}, 0)^{\mathrm{ab}} \to*
\prod_{n \in \mathbb{N}} \mathrm{Multiplicative}\,\mathbb{Z}$ of `productWindingHom`. -/
def abelianizationWindingHom :
    Group.Abelianization (FundamentalGroup HawaiianEarring 0) →* (ℕ → Multiplicative ℤ) :=
  Group.Abelianization.lift productWindingHom

/-- Defining formula for `HawaiianEarring.abelianizationWindingHom`. -/
theorem abelianizationWindingHom_def :
    abelianizationWindingHom = Group.Abelianization.lift productWindingHom := (rfl)

/-- Evaluation of `HawaiianEarring.abelianizationWindingHom` on `Abelianization.of g`. -/
@[simp, grind =] theorem abelianizationWindingHom_of (g : FundamentalGroup HawaiianEarring 0) :
    abelianizationWindingHom (Group.Abelianization.of g) = productWindingHom g :=
  Group.Abelianization.lift_apply_of productWindingHom g

private def dyadicLeft (n : ℕ) : ℝ := 1 - (2 : ℝ) ^ (-(n : ℤ))

private def dyadicRight (n : ℕ) : ℝ := 1 - (2 : ℝ) ^ (-((n : ℤ) + 1))

private theorem dyadicLeft_zero : dyadicLeft 0 = 0 := by simp [dyadicLeft]

private theorem dyadicRight_eq_dyadicLeft_succ (n : ℕ) : dyadicRight n = dyadicLeft (n + 1) := by
  simp [dyadicLeft, dyadicRight]

private theorem dyadicLeft_mono : StrictMono dyadicLeft := fun m n hmn ↦ by
  dsimp [dyadicLeft]
  linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : -(n : ℤ) < -(m : ℤ))]

private theorem dyadicRight_lt_one (n : ℕ) : dyadicRight n < 1 := by
  dsimp [dyadicRight]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (-((n : ℤ) + 1)) by positivity]

private def clampedAffine (n : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((2 : ℝ) ^ (n + 1) * (t - dyadicLeft n)))

private theorem continuous_clampedAffine (n : ℕ) : Continuous (clampedAffine n) :=
  continuous_const.min
    (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))

private theorem clampedAffine_of_le_left {n : ℕ} {t : ℝ} (ht : t ≤ dyadicLeft n) :
    clampedAffine n t = 0 := by
  dsimp [clampedAffine]
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)),
    min_eq_right zero_le_one]

private theorem dyadicRight_sub_dyadicLeft (n : ℕ) :
    dyadicRight n - dyadicLeft n = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
  dsimp [dyadicLeft, dyadicRight]
  rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring,
    show (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-(n : ℤ) - 1) by
      rw [zpow_sub₀ (by norm_num), zpow_one]; ring]; ring

private theorem clampedAffine_of_right_le {n : ℕ} {t : ℝ} (ht : dyadicRight n ≤ t) :
    clampedAffine n t = 1 := by
  dsimp [clampedAffine]
  have hge1 : 1 ≤ (2 : ℝ) ^ (n + 1) * (t - dyadicLeft n) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
      _ = (2 : ℝ) ^ (n + 1) * (dyadicRight n - dyadicLeft n) := by rw [dyadicRight_sub_dyadicLeft]
      _ ≤ (2 : ℝ) ^ (n + 1) * (t - dyadicLeft n) := by gcongr
  rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]

private theorem clampedAffine_of_mem_Icc {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (dyadicLeft n) (dyadicRight n)) :
    clampedAffine n t = (2 : ℝ) ^ (n + 1) * (t - dyadicLeft n) := by
  dsimp [clampedAffine]
  have h0 : 0 ≤ (2 : ℝ) ^ (n + 1) * (t - dyadicLeft n) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)
  have h1 : (2 : ℝ) ^ (n + 1) * (t - dyadicLeft n) ≤ 1 := by
    calc
      (2 : ℝ) ^ (n + 1) * (t - dyadicLeft n)
        ≤ (2 : ℝ) ^ (n + 1) * (dyadicRight n - dyadicLeft n) := by have := ht.2; gcongr
      _ = 1 := by rw [dyadicRight_sub_dyadicLeft, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  rw [max_eq_right h0, min_eq_right h1]

private def dyadicTerm (S : Set ℕ) (n : ℕ) (t : I) : ℂ :=
  S.indicator
    (fun m ↦ (1 - (Circle.exp (2 * Real.pi * clampedAffine m (t : ℝ)) : ℂ)) / ((m : ℂ) + 1)) n

private theorem continuous_dyadicTerm (S : Set ℕ) (n : ℕ) : Continuous (dyadicTerm S n) := by
  classical
  have h : dyadicTerm S n = fun t : I ↦ if n ∈ S then
      (1 - (Circle.exp (2 * Real.pi * clampedAffine n (t : ℝ)) : ℂ)) / ((n : ℂ) + 1) else 0 := by
    ext t; simp [dyadicTerm, Set.indicator_apply]
  rw [h]; split_ifs
  · have := continuous_clampedAffine n; fun_prop
  · exact continuous_const

private theorem dyadicTerm_eq_zero_of_notMem_Ioo (S : Set ℕ) {n : ℕ} {t : I}
    (ht : (t : ℝ) ∉ Set.Ioo (dyadicLeft n) (dyadicRight n)) : dyadicTerm S n t = 0 := by
  classical simp only [dyadicTerm, Set.indicator_apply]; split_ifs
  · rcases lt_or_ge (dyadicLeft n) (t : ℝ) with hlt | hle
    · rw [clampedAffine_of_right_le (not_lt.mp fun h ↦ ht ⟨hlt, h⟩)]; simp
    · rw [clampedAffine_of_le_left hle]; simp
  · rfl

private theorem dyadicTerm_mem_hawaiianPetalSet (S : Set ℕ) (n : ℕ) (t : I) :
    dyadicTerm S n t ∈ hawaiianPetalSet n := by
  classical simp only [dyadicTerm, Set.indicator_apply]; split_ifs
  · simpa only [coe_petalIncl_apply] using petalIncl_mem_hawaiianPetalSet n _
  · exact zero_mem_hawaiianPetalSet n

private theorem exists_dyadic_interval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ n : ℕ, t ∈ Set.Icc (dyadicLeft n) (dyadicRight n) := by
  by_contra! h
  have hall (n : ℕ) : dyadicLeft n ≤ t := by
    induction n with
    | zero => simpa [dyadicLeft_zero] using ht0
    | succ n ih => rw [← dyadicRight_eq_dyadicLeft_succ]; exact le_of_not_ge fun hle ↦ h n ⟨ih, hle⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht1) (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hle := hall N; dsimp [dyadicLeft] at hle; linarith

private def subsetLoopComplex (S : Set ℕ) (t : I) : ℂ := ∑' n : ℕ, dyadicTerm S n t

private theorem dyadicTerm_eq_zero_of_mem_Icc_of_ne (S : Set ℕ) {m n : ℕ} (hmn : m ≠ n) {t : I}
    (ht : (t : ℝ) ∈ Set.Icc (dyadicLeft n) (dyadicRight n)) : dyadicTerm S m t = 0 := by
  refine dyadicTerm_eq_zero_of_notMem_Ioo S fun htm ↦ ?_
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : dyadicRight m ≤ dyadicLeft n := by
      rw [dyadicRight_eq_dyadicLeft_succ]; exact dyadicLeft_mono.monotone (Nat.succ_le_of_lt hlt)
    linarith [htm.2, ht.1]
  · have hle : dyadicRight n ≤ dyadicLeft m := by
      rw [dyadicRight_eq_dyadicLeft_succ]; exact dyadicLeft_mono.monotone (Nat.succ_le_of_lt hgt)
    linarith [ht.2, htm.1]

private theorem subsetLoopComplex_eq_of_mem_Icc (S : Set ℕ) {n : ℕ} {t : I}
    (ht : (t : ℝ) ∈ Set.Icc (dyadicLeft n) (dyadicRight n)) :
    subsetLoopComplex S t = dyadicTerm S n t :=
  tsum_eq_single n fun _ hmn ↦ dyadicTerm_eq_zero_of_mem_Icc_of_ne S hmn ht

private theorem dyadicTerm_one (S : Set ℕ) (n : ℕ) : dyadicTerm S n 1 = 0 :=
  dyadicTerm_eq_zero_of_notMem_Ioo S fun ht ↦ by
    have : ((1 : I) : ℝ) = 1 := rfl; linarith [ht.2, dyadicRight_lt_one n]

private theorem subsetLoopComplex_zero (S : Set ℕ) : subsetLoopComplex S 0 = 0 := by
  have h0 (n : ℕ) : dyadicTerm S n 0 = 0 := dyadicTerm_eq_zero_of_notMem_Ioo S fun ht ↦ by
    have : (0 : ℝ) ≤ dyadicLeft n := by
      rw [← dyadicLeft_zero]; exact dyadicLeft_mono.monotone n.zero_le
    have : ((0 : I) : ℝ) = 0 := rfl; linarith [ht.1]
  simp [subsetLoopComplex, h0]

private theorem subsetLoopComplex_one (S : Set ℕ) : subsetLoopComplex S 1 = 0 := by
  simp [subsetLoopComplex, dyadicTerm_one]

private theorem subsetLoopComplex_mem_hawaiianEarringSet (S : Set ℕ) (t : I) :
    subsetLoopComplex S t ∈ hawaiianEarringSet := by
  rcases eq_or_lt_of_le (t.property.2 : (t : ℝ) ≤ 1) with ht1 | ht1
  · have ht_eq : t = 1 := Subtype.ext ht1
    rw [ht_eq, subsetLoopComplex_one]
    exact mem_hawaiianEarringSet_iff.mpr ⟨0, zero_mem_hawaiianPetalSet 0⟩
  · obtain ⟨n, htn⟩ := exists_dyadic_interval t.property.1 ht1
    rw [subsetLoopComplex_eq_of_mem_Icc S htn]
    exact mem_hawaiianEarringSet_iff.mpr ⟨n, dyadicTerm_mem_hawaiianPetalSet S n t⟩

private theorem tendstoUniformly_subsetLoopComplex (S : Set ℕ) :
    TendstoUniformly (fun N (t : I) ↦ ∑ n ∈ Finset.range N, dyadicTerm S n t)
      (subsetLoopComplex S) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN t
  have hbound : 2 / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hN₀; have := Nat.cast_le (α := ℝ).mpr hN; nlinarith
  rcases eq_or_lt_of_le (t.property.2 : (t : ℝ) ≤ 1) with ht1 | ht1
  · have ht_eq : t = 1 := Subtype.ext ht1
    rw [ht_eq]; simpa [subsetLoopComplex_one, dyadicTerm_one] using hε
  · obtain ⟨n, htn⟩ := exists_dyadic_interval t.property.1 ht1
    have htsum := subsetLoopComplex_eq_of_mem_Icc S htn
    rcases lt_or_ge n N with hnN | hnN
    · have hsum : ∑ m ∈ Finset.range N, dyadicTerm S m t = dyadicTerm S n t :=
        Finset.sum_eq_single n (fun m _ hmn ↦ dyadicTerm_eq_zero_of_mem_Icc_of_ne S hmn htn)
          (fun hnot ↦ absurd (Finset.mem_range.mpr hnN) hnot)
      simpa [htsum, hsum] using hε
    · have hsum : ∑ m ∈ Finset.range N, dyadicTerm S m t = 0 := Finset.sum_eq_zero fun m hm ↦
        dyadicTerm_eq_zero_of_mem_Icc_of_ne S
          (ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) hnN)) htn
      rw [htsum, hsum, dist_zero_right]
      exact (norm_le_of_mem_hawaiianPetalSet (dyadicTerm_mem_hawaiianPetalSet S n t)).trans_lt <|
        (by gcongr : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1)).trans_lt hbound

private theorem continuous_subsetLoopComplex (S : Set ℕ) : Continuous (subsetLoopComplex S) :=
  (tendstoUniformly_subsetLoopComplex S).continuous <| .of_forall fun _ ↦ by
    have := fun n : ℕ ↦ continuous_dyadicTerm S n; fun_prop

/-- The **infinite-concatenation subset loop** $\ell_S \colon [0, 1] \to \mathbb{H}$ associated to
an arbitrary subset $S \subseteq \mathbb{N}$: on $[1 - 2^{-n}, 1 - 2^{-(n + 1)}]$, $\ell_S$
traverses $\ell_n$ at speed $2^{n + 1}$ when $n \in S$ and stays at $0$ when $n \notin S$. -/
def subsetLoop (S : Set ℕ) : Path (0 : HawaiianEarring) 0 where
  toFun t := ⟨subsetLoopComplex S t, subsetLoopComplex_mem_hawaiianEarringSet S t⟩
  continuous_toFun := (continuous_subsetLoopComplex S).subtype_mk _
  source' := Subtype.ext (subsetLoopComplex_zero S)
  target' := Subtype.ext (subsetLoopComplex_one S)

private theorem coe_subsetLoop_eq_complex (S : Set ℕ) (t : I) :
    (subsetLoop S t : ℂ) = subsetLoopComplex S t := (rfl)

/-- Defining series formula for `HawaiianEarring.subsetLoop` in complex coordinates. -/
theorem coe_subsetLoop_def (S : Set ℕ) (t : I) :
    (subsetLoop S t : ℂ) = ∑' n : ℕ, S.indicator (fun k ↦ (1 - (Circle.exp (2 * Real.pi *
      min 1 (max 0 ((2 : ℝ) ^ (k + 1) * ((t : ℝ) - (1 - (2 : ℝ) ^ (-(k : ℤ))))))) : ℂ)) /
      ((k : ℂ) + 1)) n := (rfl)

/-- Evaluation of `subsetLoop S` on $[1 - 2^{-n}, 1 - 2^{-(n + 1)}]$ when $n \in S$. -/
theorem subsetLoop_apply_of_mem_dyadic_of_mem {S : Set ℕ} {n : ℕ} (hn : n ∈ S) {t : I}
    (ht0 : 1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ)) (ht1 : (t : ℝ) ≤ 1 - (2 : ℝ) ^ (-((n : ℤ) + 1))) :
    (subsetLoop S t : ℂ) = (1 - (Circle.exp (2 * Real.pi *
      ((2 : ℝ) ^ (n + 1) * ((t : ℝ) - (1 - (2 : ℝ) ^ (-(n : ℤ)))))) : ℂ)) / ((n : ℂ) + 1) := by
  have htn : (t : ℝ) ∈ Set.Icc (dyadicLeft n) (dyadicRight n) := ⟨ht0, ht1⟩
  rw [coe_subsetLoop_eq_complex, subsetLoopComplex_eq_of_mem_Icc S htn]
  simp only [dyadicTerm, Set.indicator_of_mem hn, clampedAffine_of_mem_Icc htn, dyadicLeft]

/-- Evaluation of `subsetLoop S` on $[1 - 2^{-n}, 1 - 2^{-(n + 1)}]$ when $n \notin S$. -/
theorem subsetLoop_apply_of_mem_dyadic_of_notMem {S : Set ℕ} {n : ℕ} (hn : n ∉ S) {t : I}
    (ht0 : 1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ (t : ℝ)) (ht1 : (t : ℝ) ≤ 1 - (2 : ℝ) ^ (-((n : ℤ) + 1))) :
    subsetLoop S t = 0 := by
  ext; have htn : (t : ℝ) ∈ Set.Icc (dyadicLeft n) (dyadicRight n) := ⟨ht0, ht1⟩
  rw [coe_subsetLoop_eq_complex, coe_zero, subsetLoopComplex_eq_of_mem_Icc S htn]
  simp [dyadicTerm, Set.indicator_of_notMem hn]

private theorem pinchRetract_subsetLoop_of_notMem {S : Set ℕ} {n : ℕ} (hn : n ∉ S) (t : I) :
    pinchRetract n (subsetLoop S t) = 1 := by
  rcases eq_or_lt_of_le (t.property.2 : (t : ℝ) ≤ 1) with ht1 | ht1
  · have ht_eq : t = 1 := Subtype.ext ht1; rw [ht_eq, Path.target, pinchRetract_zero]
  · obtain ⟨m, htm⟩ := exists_dyadic_interval t.property.1 ht1
    rcases eq_or_ne m n with rfl | hmn
    · rw [subsetLoop_apply_of_mem_dyadic_of_notMem hn htm.1 htm.2, pinchRetract_zero]
    · refine pinchRetract_of_mem_hawaiianPetalSet_ne hmn ?_
      rw [coe_subsetLoop_eq_complex, subsetLoopComplex_eq_of_mem_Icc S htm]
      exact dyadicTerm_mem_hawaiianPetalSet S m t

private theorem pinchRetract_subsetLoop_of_mem {S : Set ℕ} {n : ℕ} (hn : n ∈ S) (t : I) :
    pinchRetract n (subsetLoop S t) = Circle.exp (2 * Real.pi * clampedAffine n (t : ℝ)) := by
  rcases eq_or_lt_of_le (t.property.2 : (t : ℝ) ≤ 1) with ht1 | ht1
  · have ht_eq : t = 1 := Subtype.ext ht1
    have h1 : clampedAffine n ((1 : I) : ℝ) = 1 :=
      clampedAffine_of_right_le (dyadicRight_lt_one n).le
    rw [ht_eq, Path.target, pinchRetract_zero, h1, mul_one, Circle.exp_two_pi]
  · obtain ⟨m, htm⟩ := exists_dyadic_interval t.property.1 ht1
    rcases eq_or_ne m n with rfl | hmn
    · have heq : subsetLoop S t =
          petalIncl m (Circle.exp (2 * Real.pi * clampedAffine m (t : ℝ))) := by
        ext
        rw [coe_subsetLoop_eq_complex, subsetLoopComplex_eq_of_mem_Icc S htm, coe_petalIncl_apply]
        simp [dyadicTerm, Set.indicator_of_mem hn]
      rw [heq, pinchRetract_petalIncl_self]
    · have hpinch : pinchRetract n (subsetLoop S t) = 1 := by
        refine pinchRetract_of_mem_hawaiianPetalSet_ne hmn ?_
        rw [coe_subsetLoop_eq_complex, subsetLoopComplex_eq_of_mem_Icc S htm]
        exact dyadicTerm_mem_hawaiianPetalSet S m t
      rw [hpinch]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : (t : ℝ) ≤ dyadicLeft n := htm.2.trans <| by
          rw [dyadicRight_eq_dyadicLeft_succ]
          exact dyadicLeft_mono.monotone (Nat.succ_le_of_lt hlt)
        rw [clampedAffine_of_le_left hle, mul_zero, Circle.exp_zero]
      · have hge : dyadicRight n ≤ (t : ℝ) := (by
          rw [dyadicRight_eq_dyadicLeft_succ]
          exact dyadicLeft_mono.monotone (Nat.succ_le_of_lt hgt) :
            dyadicRight n ≤ dyadicLeft m).trans htm.1
        rw [clampedAffine_of_right_le hge, mul_one, Circle.exp_two_pi]

/-- Winding-homomorphism evaluation on `subsetLoop S` when $n \in S$. -/
theorem petalWindingHom_subsetLoop_of_mem {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    petalWindingHom n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S))) =
      Multiplicative.ofAdd 1 := by
  rw [petalWindingHom_fromPath]
  refine congrArg Multiplicative.ofAdd <|
    Circle.degree_eq_of_sub_eq ((subsetLoop S).map (pinchRetract n).continuous)
      (θ := fun t : I ↦ 2 * Real.pi * clampedAffine n (t : ℝ))
      (by have := continuous_clampedAffine n; fun_prop)
      (fun t ↦ (pinchRetract_subsetLoop_of_mem hn t).symm) (n := 1) ?_
  have h0 : clampedAffine n ((0 : I) : ℝ) = 0 := clampedAffine_of_le_left <| by
    change (0 : ℝ) ≤ dyadicLeft n; rw [← dyadicLeft_zero]; exact dyadicLeft_mono.monotone n.zero_le
  have h1 : clampedAffine n ((1 : I) : ℝ) = 1 :=
    clampedAffine_of_right_le (dyadicRight_lt_one n).le
  rw [h1, h0]; simp

/-- Winding-homomorphism evaluation on `subsetLoop S` when $n \notin S$. -/
theorem petalWindingHom_subsetLoop_of_notMem {S : Set ℕ} {n : ℕ} (hn : n ∉ S) :
    petalWindingHom n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S))) =
      1 := by
  rw [petalWindingHom_fromPath, Circle.degree_congr _ (Path.refl (1 : Circle))
    (fun t ↦ pinchRetract_subsetLoop_of_notMem hn t), Circle.degree_refl, ofAdd_zero]

/-- Exact Kronecker winding-number formula for `subsetLoop S`: $w_n([\ell_S]) = \mathbf{1}_S(n)$. -/
theorem petalWindingHom_subsetLoop (S : Set ℕ) (n : ℕ) :
    petalWindingHom n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S))) =
      Multiplicative.ofAdd (S.indicator 1 n) := by
  by_cases hn : n ∈ S
  · simp [hn, petalWindingHom_subsetLoop_of_mem]
  · simp [hn, petalWindingHom_subsetLoop_of_notMem]

/-- Additive winding-number formula for `subsetLoop S`: $w_n([\ell_S]) = \mathbf{1}_S(n)$. -/
theorem petalWinding_subsetLoop (S : Set ℕ) (n : ℕ) :
    petalWinding n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S))) =
      S.indicator 1 n := by
  rw [petalWinding_def, petalWindingHom_subsetLoop, toAdd_ofAdd]

/-- Additive winding-number evaluation on `subsetLoop S` when $n \in S$. -/
theorem petalWinding_subsetLoop_of_mem {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    petalWinding n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S))) = 1 := by
  rw [petalWinding_def, petalWindingHom_subsetLoop_of_mem hn, toAdd_ofAdd]

/-- Additive winding-number evaluation on `subsetLoop S` when $n \notin S$. -/
theorem petalWinding_subsetLoop_of_notMem {S : Set ℕ} {n : ℕ} (hn : n ∉ S) :
    petalWinding n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S))) = 0 := by
  rw [petalWinding_def, petalWindingHom_subsetLoop_of_notMem hn, toAdd_one]

/-- The assignment $S \mapsto [\ell_S]$ from `Set ℕ` into $\pi_1(\mathbb{H}, 0)$ is injective. -/
theorem injective_fromPath_subsetLoop :
    Injective (fun S : Set ℕ ↦
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S))) := by
  intro S T hST; ext n
  have h := congrArg (petalWinding n) hST
  rw [petalWinding_subsetLoop, petalWinding_subsetLoop] at h
  by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T <;> simp_all

/-- The assignment $S \mapsto [\ell_S]^{\mathrm{ab}}$ from `Set ℕ` into
$\pi_1(\mathbb{H}, 0)^{\mathrm{ab}}$ is injective. -/
theorem injective_abelianization_subsetLoop :
    Injective (fun S : Set ℕ ↦
      Group.Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (subsetLoop S)))) := by
  intro S T hST; ext n
  have h := congrArg (fun x ↦ (abelianizationWindingHom x n).toAdd) hST
  simp only [abelianizationWindingHom_of, productWindingHom_apply, ← petalWinding_def,
    petalWinding_subsetLoop] at h
  by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T <;> simp_all

private theorem not_countable_set_nat : ¬ Countable (Set ℕ) := fun _ ↦
  let ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  Function.cantor_surjective f hf

/-- The fundamental group $\pi_1(\mathbb{H}, 0)$ of the Hawaiian earring is **uncountable**. -/
theorem not_countable_fundamentalGroup :
    ¬ Countable (FundamentalGroup HawaiianEarring 0) :=
  fun _ ↦ not_countable_set_nat injective_fromPath_subsetLoop.countable

/-- The abelianized fundamental group $\pi_1(\mathbb{H}, 0)^{\mathrm{ab}}$ of the Hawaiian earring
is **uncountable**. -/
theorem not_countable_abelianization_fundamentalGroup :
    ¬ Countable (Group.Abelianization (FundamentalGroup HawaiianEarring 0)) :=
  fun _ ↦ not_countable_set_nat injective_abelianization_subsetLoop.countable

end HawaiianEarring

/-! ### Part 6: Closed Base Embedding into the Topological Cone and Cone Contrast -/

namespace TopCone

/-- For every topological space $X$, the canonical base inclusion $\mathrm{incl}_X \colon X \to CX$
($x \mapsto [1, x]$) into the topological cone `TopCone X` is a closed topological embedding. -/
theorem isClosedEmbedding_incl (X : Type*) [TopologicalSpace X] :
    Topology.IsClosedEmbedding (TopCone.incl X) := by
  refine .of_continuous_injective_isClosedMap (TopCone.incl X).continuous
    TopCone.incl_injective fun F hF ↦ ?_
  rw [← isOpen_compl_iff, TopCone.isOpen_iff, preimage_compl, isOpen_compl_iff]
  have hpre : TopCone.mkCone X ⁻¹' (TopCone.incl X '' F) = ({1} : Set I) ×ˢ F := by
    ext ⟨s, x⟩
    simp only [mem_preimage, mem_image, mem_prod, mem_singleton_iff,
      TopCone.incl_apply, TopCone.mkCone_eq_mkCone_iff]
    constructor
    · rintro ⟨y, hy, ⟨h1, _⟩ | ⟨rfl, rfl⟩⟩
      · exact absurd h1 one_ne_zero
      · exact ⟨rfl, hy⟩
    · rintro ⟨rfl, hx⟩; exact ⟨x, hx, .inr ⟨rfl, rfl⟩⟩
  rw [hpre]; exact isClosed_singleton.prod hF

end TopCone

namespace HawaiianEarring

/-- The topological cone $C\mathbb{H}$ (`TopCone HawaiianEarring`) is semilocally simply connected.
-/
instance instSemilocallySimplyConnectedSpaceTopCone :
    TauCeti.SemilocallySimplyConnectedSpace (TopCone HawaiianEarring) := inferInstance

/-- The canonical base inclusion $\mathbb{H} \hookrightarrow C\mathbb{H}$ is a closed topological
embedding. -/
theorem isClosedEmbedding_topCone_incl :
    Topology.IsClosedEmbedding (TopCone.incl HawaiianEarring) :=
  TopCone.isClosedEmbedding_incl HawaiianEarring

/-- Cone embedding contrast: `TopCone HawaiianEarring` is contractible, simply connected, and
semilocally simply connected, while `TopCone.incl HawaiianEarring` is a closed topological embedding
of the compact metrizable non-semilocally-simply-connected space `HawaiianEarring` into
`TopCone HawaiianEarring`. -/
theorem topCone_contractible_semilocallySimplyConnected_contrast :
    ContractibleSpace (TopCone HawaiianEarring) ∧
      SimplyConnectedSpace (TopCone HawaiianEarring) ∧
      TauCeti.SemilocallySimplyConnectedSpace (TopCone HawaiianEarring) ∧
      Topology.IsClosedEmbedding (TopCone.incl HawaiianEarring) ∧
      ¬ TauCeti.SemilocallySimplyConnectedSpace HawaiianEarring :=
  ⟨inferInstance, inferInstance, inferInstance, isClosedEmbedding_topCone_incl,
    not_semilocallySimplyConnectedSpace⟩

end HawaiianEarring

end TauCeti

end
