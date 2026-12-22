module

public import PaperLib.RingTheory.Bezout.MaximalSpectrum
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.DedekindDomain.Dvr
import PaperLib.RingTheory.Bezout.Basic

/-!
# Olberding's Theorem: 1-Dimensional Prüfer Domains with Nonzero Jacobson Radical

This module formalizes Olberding's globalization theorem characterizing $1$-dimensional Bézout
domains with nonzero Jacobson radical: an integral domain $D$ of Krull dimension at most $1$
(`Ring.DimensionLEOne D`) with $\mathcal{J}(D) \ne \bot$ is a Bézout domain if and only if its
localization $D_M$ at every maximal ideal $M \in \mathrm{Max}(D)$ is a valuation domain
(`ValuationRing`).

Starting from comaximality $(\mathcal{J}(D): \{x\}) \sqcup (x) = \top$ in dimension at most $1$,
opposite divisibility colon ideals refine modulo $\mathcal{J}(D)$ to a partition of unity
$e + f = 1$ with $e f \in \mathcal{J}(D)$ controlling local divisibility between $a$ and $b$.
Radical divisibility into powers of $e f \in \mathcal{J}(D)$ then produces an exponent
$n \in \mathbb{N}$ for which Olberding's product $(a - e^n)(b - f^n)$ generates $(a, b)$ globally
whenever $a, b \in \mathcal{J}(D) \setminus \{0\}$. Multiplying arbitrary nonzero elements by a
fixed nonzero element of $\mathcal{J}(D)$ and cancelling yields `IsBezout D`, from which atomic
and ACCP (`WfDvdMonoid`) $1$-dimensional Prüfer domains with nonzero Jacobson radical are shown to
be both unique factorization domains and principal ideal domains. Finally, the localization
$\mathbb{Z}_{(2)}$ provides an active $1$-dimensional non-field witness satisfying all hypotheses
simultaneously.

## Main declarations

- `PaperLib.Ring.DimensionLEOne.jacobson_bot_colon_sup_span_eq_top`,
  `PaperLib.Ring.DimensionLEOne.exists_add_mul_eq_one_and_mul_mem_jacobson_bot`,
  `PaperLib.exists_partition_of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime`:
  comaximality $(\mathcal{J}(D): \{x\}) \sqcup (x) = \top$ and local divisibility partitions
  $e + f = 1$ with $e f \in \mathcal{J}(D)$ in $1$-dimensional rings and domains with nonzero
  Jacobson radical.
- `PaperLib.MaximalSpectrum.local_dvd_left_of_mem`,
  `PaperLib.MaximalSpectrum.local_dvd_right_of_mem`,
  `PaperLib.Ideal.mul_mem_span_pair_of_mul_eq_mul`,
  `PaperLib.MaximalSpectrum.local_dvd_left_of_pow_eq`,
  `PaperLib.MaximalSpectrum.local_dvd_right_of_pow_eq`,
  `PaperLib.MaximalSpectrum.exists_notMem_mul_mem_span_pair_of_pow_eq`: local divisibility and
  local ideal membership for Olberding's generator $(a - e^n)(b - f^n)$ over commutative rings.
- `PaperLib.span_pair_isPrincipal_of_mem_jacobson_bot_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_dimensionLEOne_of_jacobson_ne_bot`,
  `PaperLib.IsBezout.of_dimensionLEOne_of_ringJacobson_ne_bot`,
  `PaperLib.IsBezout.iff_forall_valuationRing_atPrime_of_dimensionLEOne_of_jacobson_ne_bot`:
  Olberding's theorem and the equivalence between `IsBezout D` and maximal-localization valuation
  structure when $\dim D \le 1$ and $\mathcal{J}(D) \ne \bot$.
- `PaperLib.uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors`,
  `PaperLib.isPrincipalIdealRing_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors`,
  `PaperLib.uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_wfDvdMonoid`,
  `PaperLib.isPrincipalIdealRing_of_dimensionLEOne_of_jacobson_ne_bot_of_wfDvdMonoid`: atomic and
  ACCP $1$-dimensional Prüfer domains with nonzero Jacobson radical are UFDs and PIDs.
- `PaperLib.Int.dimensionLEOne_localizationAtPrime_two`,
  `PaperLib.Int.jacobson_bot_localizationAtPrime_two_ne_bot`,
  `PaperLib.Int.olberding_isBezout_localizationAtPrime_two`: active $1$-dimensional non-field
  witness on $\mathbb{Z}_{(2)}$.

## Source correspondence

- Subsection:
  `PaperLib.exists_partition_of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime`,
  `PaperLib.MaximalSpectrum.local_dvd_left_of_pow_eq`,
  `PaperLib.IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.iff_forall_valuationRing_atPrime_of_dimensionLEOne_of_jacobson_ne_bot`,
  `PaperLib.uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors`,
  `PaperLib.Int.olberding_isBezout_localizationAtPrime_two`.
- Lemma:
  `PaperLib.Ring.DimensionLEOne.jacobson_bot_colon_sup_span_eq_top`,
  `PaperLib.Ring.DimensionLEOne.exists_add_mul_eq_one_and_mul_mem_jacobson_bot`,
  `PaperLib.exists_partition_of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime`.
- Lemma:
  `PaperLib.MaximalSpectrum.local_dvd_left_of_mem`,
  `PaperLib.MaximalSpectrum.local_dvd_right_of_mem`,
  `PaperLib.Ideal.mul_mem_span_pair_of_mul_eq_mul`,
  `PaperLib.MaximalSpectrum.local_dvd_left_of_pow_eq`,
  `PaperLib.MaximalSpectrum.local_dvd_right_of_pow_eq`,
  `PaperLib.MaximalSpectrum.exists_notMem_mul_mem_span_pair_of_pow_eq`.
- Theorem:
  `PaperLib.span_pair_isPrincipal_of_mem_jacobson_bot_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime`,
  `PaperLib.IsBezout.of_dimensionLEOne_of_jacobson_ne_bot`,
  `PaperLib.IsBezout.of_dimensionLEOne_of_ringJacobson_ne_bot`,
  `PaperLib.IsBezout.iff_forall_valuationRing_atPrime_of_dimensionLEOne_of_jacobson_ne_bot`.
- Corollary:
  `PaperLib.uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors`,
  `PaperLib.isPrincipalIdealRing_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors`,
  `PaperLib.uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_wfDvdMonoid`,
  `PaperLib.isPrincipalIdealRing_of_dimensionLEOne_of_jacobson_ne_bot_of_wfDvdMonoid`.
- Remark:
  `PaperLib.Int.dimensionLEOne_localizationAtPrime_two`,
  `PaperLib.Int.jacobson_bot_localizationAtPrime_two_ne_bot`,
  `PaperLib.Int.olberding_isBezout_localizationAtPrime_two`.
-/

public section

namespace PaperLib

section OlberdingPartitionRing

variable {D : Type*} [CommRing D] [Ring.DimensionLEOne D]

/-- In a commutative ring $D$ in which every nonzero prime ideal is maximal
(`Ring.DimensionLEOne D`) with nonzero Jacobson radical `Ideal.jacobson (⊥ : Ideal D) ≠ ⊥`, for
every $x \in D$, the conductor ideal $(\mathcal{J}(D) : \{x\})$ and the principal ideal $(x)$ are
comaximal: $(\mathcal{J}(D) : \{x\}) \sqcup (x) = \top$. -/
theorem Ring.DimensionLEOne.jacobson_bot_colon_sup_span_eq_top
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) (x : D) :
    (Ideal.jacobson (⊥ : Ideal D)).colon {x} ⊔ Ideal.span {x} = ⊤ := by
  obtain ⟨j₀, hj₀J, hj₀0⟩ := (Submodule.ne_bot_iff _).mp hJ
  let C : Ideal D := (Ideal.jacobson (⊥ : Ideal D)).colon {x}
  change C ⊔ Ideal.span {x} = ⊤
  by_contra hne
  obtain ⟨M, hM, hle⟩ := (C ⊔ Ideal.span {x}).exists_le_maximal hne
  have : M.IsPrime := hM.isPrime
  have hxM : x ∈ M := hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x))
  obtain ⟨m, hm⟩ := Ring.DimensionLEOne.exists_localization_dvd_pow_of_mem M hxM hj₀0
  obtain ⟨s, hsM, hsk_mem⟩ := Localization.AtPrime.exists_notMem_mem_divColon_of_dvd M hm
  obtain ⟨k, hsk⟩ := Ideal.mem_divColon_iff.mp hsk_mem
  have hsxmJ : s * x ^ m ∈ Ideal.jacobson (⊥ : Ideal D) :=
    hsk ▸ (Ideal.jacobson (⊥ : Ideal D)).mul_mem_right k hj₀J
  have hsC : s ∈ C := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul,
      Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum]
    intro N
    have hN := Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum.mp hsxmJ N
    rcases N.isMaximal.isPrime.mul_mem_iff_mem_or_mem.mp hN with hsN | hxmN
    · exact N.asIdeal.mul_mem_right x hsN
    · exact N.asIdeal.mul_mem_left s (N.isMaximal.isPrime.mem_of_pow_mem m hxmN)
  exact hsM (hle (Submodule.mem_sup_left hsC))

/-- In a commutative ring $D$ in which every nonzero prime ideal is maximal
(`Ring.DimensionLEOne D`) with nonzero Jacobson radical `Ideal.jacobson (⊥ : Ideal D) ≠ ⊥`, for
every $x \in D$ there exist $e, y \in D$ such that $e + y x = 1$ and $e x \in \mathcal{J}(D)$. -/
theorem Ring.DimensionLEOne.exists_add_mul_eq_one_and_mul_mem_jacobson_bot
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) (x : D) :
    ∃ e y : D, e + y * x = 1 ∧ e * x ∈ Ideal.jacobson (⊥ : Ideal D) := by
  have h1 : (1 : D) ∈ (Ideal.jacobson (⊥ : Ideal D)).colon {x} ⊔ Ideal.span {x} :=
    Ring.DimensionLEOne.jacobson_bot_colon_sup_span_eq_top hJ x ▸ Submodule.mem_top
  obtain ⟨e, heC, z, hz, hez⟩ := Submodule.mem_sup.mp h1
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hz
  exact ⟨e, y, by rw [mul_comm x y] at hez; exact hez, Submodule.mem_colon_singleton.mp heC⟩

end OlberdingPartitionRing

section OlberdingPartitionDomain

variable {D : Type*} [CommRing D] [IsDomain D] [Ring.DimensionLEOne D]

/-- In a $1$-dimensional integral domain $D$ with nonzero Jacobson radical
`Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`), for any $a, b \in D$ there exist
$e, f \in D$ such that $e + f = 1$, $e f \in \mathcal{J}(D)$, the image of $a$ divides the image of
$b$ in $D_M$ whenever $e \in M$, and the image of $b$ divides the image of $a$ in $D_M$ whenever
$f \in M$. -/
theorem exists_partition_of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) (a b : D) :
    ∃ e f : D, e + f = 1 ∧ e * f ∈ Ideal.jacobson (⊥ : Ideal D) ∧
      (∀ M : MaximalSpectrum D, e ∈ M.asIdeal →
        algebraMap D (Localization.AtPrime M.asIdeal) a ∣
          algebraMap D (Localization.AtPrime M.asIdeal) b) ∧
      (∀ M : MaximalSpectrum D, f ∈ M.asIdeal →
        algebraMap D (Localization.AtPrime M.asIdeal) b ∣
          algebraMap D (Localization.AtPrime M.asIdeal) a) := by
  obtain ⟨e₀, f₀, hef₀, ⟨x₀, he₀a⟩, ⟨y₀, hf₀b⟩⟩ :=
    exists_add_eq_one_and_dvd_mul_of_valuationRing_atPrime hval a b
  obtain ⟨e, y, hey, hef₀J⟩ :=
    Ring.DimensionLEOne.exists_add_mul_eq_one_and_mul_mem_jacobson_bot hJ f₀
  refine ⟨e, y * f₀, hey, ?_, ?_, ?_⟩
  · have heq : e * (y * f₀) = y * (e * f₀) := by ring
    exact heq ▸ (Ideal.jacobson (⊥ : Ideal D)).mul_mem_left y hef₀J
  · intro M heM
    have hMprime : M.asIdeal.IsPrime := M.isMaximal.isPrime
    have hfM : y * f₀ ∉ M.asIdeal := fun hfM ↦
      M.isMaximal.ne_top
        (Ideal.eq_top_of_isUnit_mem M.asIdeal (hey ▸ M.asIdeal.add_mem heM hfM) isUnit_one)
    have hfb : (y * f₀) * b = a * (y * y₀) := by linear_combination y * hf₀b
    exact Localization.AtPrime.dvd_of_mul_eq_mul_of_notMem M.asIdeal hfM hfb
  · intro M hfM
    have hMprime : M.asIdeal.IsPrime := M.isMaximal.isPrime
    have heM : e ∉ M.asIdeal := fun heM ↦
      M.isMaximal.ne_top
        (Ideal.eq_top_of_isUnit_mem M.asIdeal (hey ▸ M.asIdeal.add_mem heM hfM) isUnit_one)
    have hef₀M : e * f₀ ∈ M.asIdeal :=
      Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum.mp hef₀J M
    have hf₀M : f₀ ∈ M.asIdeal :=
      (hMprime.mul_mem_iff_mem_or_mem.mp hef₀M).resolve_left heM
    have he₀M : e₀ ∉ M.asIdeal := fun he₀M ↦
      M.isMaximal.ne_top
        (Ideal.eq_top_of_isUnit_mem M.asIdeal (hef₀ ▸ M.asIdeal.add_mem he₀M hf₀M) isUnit_one)
    exact Localization.AtPrime.dvd_of_mul_eq_mul_of_notMem M.asIdeal he₀M he₀a

end OlberdingPartitionDomain

section OlberdingLocalGenerator

variable {D : Type*} [CommRing D]

private lemma notMem_of_add_eq_one_of_mem (M : MaximalSpectrum D) {x y : D} (hxy : x + y = 1)
    (hx : x ∈ M.asIdeal) : y ∉ M.asIdeal := fun hy ↦
  M.isMaximal.ne_top
    (Ideal.eq_top_of_isUnit_mem M.asIdeal (hxy ▸ M.asIdeal.add_mem hx hy) isUnit_one)

/-- At a maximal ideal $M \in \mathrm{Max}(D)$ of a commutative ring $D$, if $b, g \in M$,
$v \notin M$, and $u v = a g$ in $D$, then the image of $(a - u)(b - v)$ divides the image of $a$
in `Localization.AtPrime M.asIdeal`. -/
theorem MaximalSpectrum.local_dvd_left_of_mem (M : MaximalSpectrum D) {a b u v g : D}
    (hbM : b ∈ M.asIdeal) (hvM : v ∉ M.asIdeal) (hgM : g ∈ M.asIdeal) (huv : u * v = a * g) :
    algebraMap D (Localization.AtPrime M.asIdeal) ((a - u) * (b - v)) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) a := by
  have hMprime : M.asIdeal.IsPrime := M.isMaximal.isPrime
  have hid : ((v - g) * (b - v)) * a = ((a - u) * (b - v)) * v := by
    linear_combination (b - v) * huv
  have hvgM : v - g ∉ M.asIdeal := fun h ↦
    hvM (by simpa using M.asIdeal.add_mem h hgM)
  have hbvM : b - v ∉ M.asIdeal := fun h ↦
    hvM (by simpa using M.asIdeal.sub_mem hbM h)
  have hwM : (v - g) * (b - v) ∉ M.asIdeal :=
    M.asIdeal.primeCompl.mul_mem hvgM hbvM
  exact Localization.AtPrime.dvd_of_mul_eq_mul_of_notMem M.asIdeal hwM hid

/-- At a maximal ideal $M \in \mathrm{Max}(D)$ of a commutative ring $D$, if $b, g \in M$,
$v \notin M$, $u v = a g$ in $D$, and the image of $a$ divides the image of $b$ in
`Localization.AtPrime M.asIdeal`, then the image of $(a - u)(b - v)$ divides the image of $b$ in
`Localization.AtPrime M.asIdeal`. -/
theorem MaximalSpectrum.local_dvd_right_of_mem (M : MaximalSpectrum D) {a b u v g : D}
    (hbM : b ∈ M.asIdeal) (hvM : v ∉ M.asIdeal) (hgM : g ∈ M.asIdeal) (huv : u * v = a * g)
    (hab : algebraMap D (Localization.AtPrime M.asIdeal) a ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b) :
    algebraMap D (Localization.AtPrime M.asIdeal) ((a - u) * (b - v)) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b :=
  dvd_trans (MaximalSpectrum.local_dvd_left_of_mem M hbM hvM hgM huv) hab

/-- In a commutative ring $D$, if $u v = a g$, then $v (a - u)(b - v)$ belongs to the $2$-generated
ideal $(a, b)$. -/
theorem Ideal.mul_mem_span_pair_of_mul_eq_mul {a b u v g : D} (huv : u * v = a * g) :
    v * ((a - u) * (b - v)) ∈ Ideal.span {a, b} := by
  have hid : v * ((a - u) * (b - v)) = a * ((v - g) * (b - v)) := by
    linear_combination (v - b) * huv
  rw [hid]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

/-- At a maximal ideal $M \in \mathrm{Max}(D)$ of a commutative ring $D$, if $e + f = 1$,
$a, b, e f \in \mathcal{J}(D)$, $e^n f^n = a^2 b^2 d'$, and the image of $b$ divides the image of
$a$ in $D_M$ whenever $f \in M$, then the image of $(a - e^n)(b - f^n)$ divides the image of $a$ in
`Localization.AtPrime M.asIdeal`. -/
theorem MaximalSpectrum.local_dvd_left_of_pow_eq (M : MaximalSpectrum D) {a b e f d' : D} {n : ℕ}
    (hef : e + f = 1) (haJ : a ∈ Ideal.jacobson (⊥ : Ideal D))
    (hbJ : b ∈ Ideal.jacobson (⊥ : Ideal D)) (hefJ : e * f ∈ Ideal.jacobson (⊥ : Ideal D))
    (hnd : e ^ n * f ^ n = a ^ 2 * b ^ 2 * d')
    (hbaM : f ∈ M.asIdeal →
      algebraMap D (Localization.AtPrime M.asIdeal) b ∣
        algebraMap D (Localization.AtPrime M.asIdeal) a) :
    algebraMap D (Localization.AtPrime M.asIdeal) ((a - e ^ n) * (b - f ^ n)) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) a := by
  have haM : a ∈ M.asIdeal := Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum.mp haJ M
  have hbM : b ∈ M.asIdeal := Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum.mp hbJ M
  have hefM : e * f ∈ M.asIdeal := Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum.mp hefJ M
  have hMprime : M.asIdeal.IsPrime := M.isMaximal.isPrime
  rcases hMprime.mul_mem_iff_mem_or_mem.mp hefM with heM | hfM
  · have hfnM : f ^ n ∉ M.asIdeal :=
      M.asIdeal.primeCompl.pow_mem (notMem_of_add_eq_one_of_mem M hef heM) n
    have hgM : a * b ^ 2 * d' ∈ M.asIdeal :=
      M.asIdeal.mul_mem_right d' (M.asIdeal.mul_mem_right (b ^ 2) haM)
    have huv : e ^ n * f ^ n = a * (a * b ^ 2 * d') := by linear_combination hnd
    exact MaximalSpectrum.local_dvd_left_of_mem M hbM hfnM hgM huv
  · have henM : e ^ n ∉ M.asIdeal :=
      M.asIdeal.primeCompl.pow_mem (notMem_of_add_eq_one_of_mem M (add_comm e f ▸ hef) hfM) n
    have hgM : b * a ^ 2 * d' ∈ M.asIdeal :=
      M.asIdeal.mul_mem_right d' (M.asIdeal.mul_mem_right (a ^ 2) hbM)
    have huv : f ^ n * e ^ n = b * (b * a ^ 2 * d') := by linear_combination hnd
    have hda := MaximalSpectrum.local_dvd_right_of_mem M haM henM hgM huv (hbaM hfM)
    rwa [mul_comm (b - f ^ n) (a - e ^ n)] at hda

/-- At a maximal ideal $M \in \mathrm{Max}(D)$ of a commutative ring $D$, if $e + f = 1$,
$a, b, e f \in \mathcal{J}(D)$, $e^n f^n = a^2 b^2 d'$, and the image of $a$ divides the image of
$b$ in $D_M$ whenever $e \in M$, then the image of $(a - e^n)(b - f^n)$ divides the image of $b$ in
`Localization.AtPrime M.asIdeal`. -/
theorem MaximalSpectrum.local_dvd_right_of_pow_eq (M : MaximalSpectrum D) {a b e f d' : D} {n : ℕ}
    (hef : e + f = 1) (haJ : a ∈ Ideal.jacobson (⊥ : Ideal D))
    (hbJ : b ∈ Ideal.jacobson (⊥ : Ideal D)) (hefJ : e * f ∈ Ideal.jacobson (⊥ : Ideal D))
    (hnd : e ^ n * f ^ n = a ^ 2 * b ^ 2 * d')
    (habM : e ∈ M.asIdeal →
      algebraMap D (Localization.AtPrime M.asIdeal) a ∣
        algebraMap D (Localization.AtPrime M.asIdeal) b) :
    algebraMap D (Localization.AtPrime M.asIdeal) ((a - e ^ n) * (b - f ^ n)) ∣
      algebraMap D (Localization.AtPrime M.asIdeal) b := by
  have heq : f + e = 1 := by rw [add_comm, hef]
  have hfeJ : f * e ∈ Ideal.jacobson (⊥ : Ideal D) := by rw [mul_comm]; exact hefJ
  have hnd' : f ^ n * e ^ n = b ^ 2 * a ^ 2 * d' := by linear_combination hnd
  have hdb := MaximalSpectrum.local_dvd_left_of_pow_eq M heq hbJ haJ hfeJ hnd' habM
  rwa [mul_comm (b - f ^ n) (a - e ^ n)] at hdb

/-- At a maximal ideal $M \in \mathrm{Max}(D)$ of a commutative ring $D$, if $e + f = 1$,
$e f \in \mathcal{J}(D)$, and $e^n f^n = a^2 b^2 d'$, then there exists $s \notin M$ such that
$s (a - e^n)(b - f^n) \in (a, b)$. -/
theorem MaximalSpectrum.exists_notMem_mul_mem_span_pair_of_pow_eq (M : MaximalSpectrum D)
    {a b e f d' : D} {n : ℕ} (hef : e + f = 1) (hefJ : e * f ∈ Ideal.jacobson (⊥ : Ideal D))
    (hnd : e ^ n * f ^ n = a ^ 2 * b ^ 2 * d') :
    ∃ s ∉ M.asIdeal, s * ((a - e ^ n) * (b - f ^ n)) ∈ Ideal.span {a, b} := by
  have hefM : e * f ∈ M.asIdeal := Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum.mp hefJ M
  have hMprime : M.asIdeal.IsPrime := M.isMaximal.isPrime
  rcases hMprime.mul_mem_iff_mem_or_mem.mp hefM with heM | hfM
  · have hfnM : f ^ n ∉ M.asIdeal :=
      M.asIdeal.primeCompl.pow_mem (notMem_of_add_eq_one_of_mem M hef heM) n
    have huv : e ^ n * f ^ n = a * (a * b ^ 2 * d') := by linear_combination hnd
    exact ⟨f ^ n, hfnM, Ideal.mul_mem_span_pair_of_mul_eq_mul huv⟩
  · have henM : e ^ n ∉ M.asIdeal :=
      M.asIdeal.primeCompl.pow_mem (notMem_of_add_eq_one_of_mem M (add_comm e f ▸ hef) hfM) n
    have huv : f ^ n * e ^ n = b * (b * a ^ 2 * d') := by linear_combination hnd
    have hsc := Ideal.mul_mem_span_pair_of_mul_eq_mul (b := a) huv
    rw [mul_comm (b - f ^ n) (a - e ^ n), Set.pair_comm b a] at hsc
    exact ⟨e ^ n, henM, hsc⟩

end OlberdingLocalGenerator

section OlberdingTheorem

variable {D : Type*} [CommRing D] [IsDomain D] [Ring.DimensionLEOne D]

/-- In a $1$-dimensional integral domain $D$ with nonzero Jacobson radical
`Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`), every $2$-generated ideal $(a, b)$
with $a, b \in \mathcal{J}(D) \setminus \{0\}$ is principal. -/
theorem span_pair_isPrincipal_of_mem_jacobson_bot_of_valuationRing_atPrime
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥)
    {a b : D} (haJ : a ∈ Ideal.jacobson (⊥ : Ideal D)) (hbJ : b ∈ Ideal.jacobson (⊥ : Ideal D))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (Ideal.span {a, b} : Ideal D).IsPrincipal := by
  obtain ⟨e, f, hef, hefJ, habM, hbaM⟩ :=
    exists_partition_of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime hval hJ a b
  have hab2 : a ^ 2 * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hb0)
  obtain ⟨k, d, hkd⟩ := Ideal.exists_dvd_pow_of_mem_jacobson_bot hefJ
    ⟨a ^ 2 * b ^ 2, mem_nonZeroDivisors_of_ne_zero hab2⟩
  let n : ℕ := k + 1
  let d' : D := d * (e * f)
  have hnd : e ^ n * f ^ n = a ^ 2 * b ^ 2 * d' := by
    calc e ^ n * f ^ n = (e * f) ^ k * (e * f) := by rw [← mul_pow, pow_succ]
      _ = a ^ 2 * b ^ 2 * d * (e * f) := by rw [hkd]
      _ = a ^ 2 * b ^ 2 * d' := by ring
  let c : D := (a - e ^ n) * (b - f ^ n)
  have hca : c ∣ a := MaximalSpectrum.dvd_iff_forall_localization_dvd.mpr fun M ↦
    MaximalSpectrum.local_dvd_left_of_pow_eq M hef haJ hbJ hefJ hnd (hbaM M)
  have hcb : c ∣ b := MaximalSpectrum.dvd_iff_forall_localization_dvd.mpr fun M ↦
    MaximalSpectrum.local_dvd_right_of_pow_eq M hef haJ hbJ hefJ hnd (habM M)
  have hc_mem : c ∈ Ideal.span {a, b} :=
    Ideal.mem_of_forall_maximalSpectrum_exists_notMem_mul_mem (Ideal.span {a, b}) fun M ↦
      MaximalSpectrum.exists_notMem_mul_mem_span_pair_of_pow_eq M hef hefJ hnd
  refine ⟨c, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hc_mem)⟩
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.mem_span_singleton.mpr hca, Ideal.mem_span_singleton.mpr hcb⟩

namespace IsBezout

/-- **Olberding's theorem**: Every $1$-dimensional integral domain $D$ with nonzero Jacobson radical
`Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`) is a Bézout domain (`IsBezout`). -/
theorem of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) :
    IsBezout D := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a₀ b₀
  by_cases ha₀ : a₀ = 0
  · subst ha₀
    exact ⟨b₀, by simp⟩
  by_cases hb₀ : b₀ = 0
  · subst hb₀
    exact ⟨a₀, by simp⟩
  obtain ⟨j₀, hj₀J, hj₀0⟩ := (Submodule.ne_bot_iff _).mp hJ
  have hjaJ : j₀ * a₀ ∈ Ideal.jacobson (⊥ : Ideal D) :=
    (Ideal.jacobson (⊥ : Ideal D)).mul_mem_right a₀ hj₀J
  have hjbJ : j₀ * b₀ ∈ Ideal.jacobson (⊥ : Ideal D) :=
    (Ideal.jacobson (⊥ : Ideal D)).mul_mem_right b₀ hj₀J
  obtain ⟨c, hc⟩ := span_pair_isPrincipal_of_mem_jacobson_bot_of_valuationRing_atPrime hval hJ
    hjaJ hjbJ (mul_ne_zero hj₀0 ha₀) (mul_ne_zero hj₀0 hb₀)
  have hcc : Ideal.span {j₀ * a₀, j₀ * b₀} = Ideal.span {c} := hc
  have hc_mem : c ∈ Ideal.span {j₀ * a₀, j₀ * b₀} :=
    hcc ▸ Ideal.mem_span_singleton_self c
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hc_mem
  let d : D := x * a₀ + y * b₀
  have hcd : c = j₀ * d := by linear_combination -hxy
  have hja_mem : j₀ * a₀ ∈ Ideal.span {c} := hcc ▸ Ideal.subset_span (by simp)
  have hjb_mem : j₀ * b₀ ∈ Ideal.span {c} := hcc ▸ Ideal.subset_span (by simp)
  have hda : d ∣ a₀ := (mul_dvd_mul_iff_left hj₀0).mp
    (hcd ▸ Ideal.mem_span_singleton.mp hja_mem)
  have hdb : d ∣ b₀ := (mul_dvd_mul_iff_left hj₀0).mp
    (hcd ▸ Ideal.mem_span_singleton.mp hjb_mem)
  have hd_mem : d ∈ Ideal.span {a₀, b₀} := Ideal.mem_span_pair.mpr ⟨x, y, rfl⟩
  refine ⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hd_mem)⟩
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.mem_span_singleton.mpr hda, Ideal.mem_span_singleton.mpr hdb⟩

/-- **Olberding's theorem** (quantified over maximal ideals via `Ideal.IsMaximal`): Every
$1$-dimensional integral domain $D$ with nonzero Jacobson radical
`Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal is a valuation ring
(`ValuationRing`) is a Bézout domain (`IsBezout`). -/
theorem of_dimensionLEOne_of_jacobson_ne_bot
    (hval : ∀ (M : Ideal D) [M.IsMaximal], ValuationRing (Localization.AtPrime M))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) :
    IsBezout D :=
  of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime
    (fun M ↦ hval M.asIdeal) hJ

/-- **Olberding's theorem** (formulated via `Ring.jacobson D`): Every $1$-dimensional integral
domain $D$ with nonzero Jacobson radical `Ring.jacobson D ≠ ⊥` whose localization at every maximal
ideal $M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`) is a Bézout domain
(`IsBezout`). -/
theorem of_dimensionLEOne_of_ringJacobson_ne_bot
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ring.jacobson D ≠ ⊥) :
    IsBezout D := by
  rw [← Ideal.jacobson_bot] at hJ
  exact of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime hval hJ

/-- Characterization of $1$-dimensional Bézout domains with nonzero Jacobson radical: an integral
domain $D$ of Krull dimension at most $1$ (`Ring.DimensionLEOne D`) with
`Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` is a Bézout domain (`IsBezout D`) if and only if its
localization `Localization.AtPrime M.asIdeal` at every maximal ideal $M \in \mathrm{Max}(D)$ is a
valuation ring (`ValuationRing`). -/
theorem iff_forall_valuationRing_atPrime_of_dimensionLEOne_of_jacobson_ne_bot
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) :
    IsBezout D ↔ ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal) :=
  ⟨fun h M ↦ @IsBezout.valuationRing_atMaximalSpectrum D _ h _ M,
    fun hval ↦ of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime hval hJ⟩

end IsBezout

/-- Every atomic $1$-dimensional integral domain $D$ with nonzero Jacobson radical
`Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`) is a unique factorization domain
(`UniqueFactorizationMonoid`). -/
theorem uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥)
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a) :
    UniqueFactorizationMonoid D :=
  @IsBezout.uniqueFactorizationMonoid_of_exists_factors D _ _
    (IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime hval hJ) hatom

/-- Every atomic $1$-dimensional integral domain $D$ with nonzero Jacobson radical
`Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`) is a principal ideal domain
(`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥)
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a) :
    IsPrincipalIdealRing D :=
  @IsBezout.isPrincipalIdealRing_of_exists_factors D _ _
    (IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime hval hJ) hatom

/-- Every $1$-dimensional integral domain $D$ satisfying ACCP (`WfDvdMonoid`) with nonzero Jacobson
radical `Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`) is a unique factorization domain
(`UniqueFactorizationMonoid`). -/
theorem uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_wfDvdMonoid
    [WfDvdMonoid D]
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) :
    UniqueFactorizationMonoid D :=
  uniqueFactorizationMonoid_of_dimensionLEOne_of_jacobson_ne_bot_of_exists_factors hval hJ
    fun a ha0 _ ↦ WfDvdMonoid.exists_factors a ha0

/-- Every $1$-dimensional integral domain $D$ satisfying ACCP (`WfDvdMonoid`) with nonzero Jacobson
radical `Ideal.jacobson (⊥ : Ideal D) ≠ ⊥` whose localization at every maximal ideal
$M \in \mathrm{Max}(D)$ is a valuation ring (`ValuationRing`) is a principal ideal domain
(`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_of_dimensionLEOne_of_jacobson_ne_bot_of_wfDvdMonoid
    [WfDvdMonoid D]
    (hval : ∀ M : MaximalSpectrum D, ValuationRing (Localization.AtPrime M.asIdeal))
    (hJ : Ideal.jacobson (⊥ : Ideal D) ≠ ⊥) :
    IsPrincipalIdealRing D :=
  @IsBezout.isPrincipalIdealRing_of_wfDvdMonoid D _
    (IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime hval hJ) _

end OlberdingTheorem

section SharpnessWitness

/-- Active $1$-dimensional witness: the localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at
$(2) \in \mathrm{Max}(\mathbb{Z})$ has Krull dimension at most $1$ (`Ring.DimensionLEOne`). -/
theorem Int.dimensionLEOne_localizationAtPrime_two :
    Ring.DimensionLEOne
      (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) := by
  have : (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal.IsPrime :=
    (MaximalSpectrum.intSpanPrime Int.prime_two).isMaximal.isPrime
  exact Ring.DimensionLEOne.localization _
    (Ideal.primeCompl_le_nonZeroDivisors (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal)

/-- Active Jacobson-radical witness: the localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at
$(2) \in \mathrm{Max}(\mathbb{Z})$ has nonzero Jacobson radical. -/
theorem Int.jacobson_bot_localizationAtPrime_two_ne_bot :
    Ideal.jacobson
      (⊥ : Ideal (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal)) ≠
      ⊥ := by
  let P := (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal
  have hP : P.IsPrime := (MaximalSpectrum.intSpanPrime Int.prime_two).isMaximal.isPrime
  let R := Localization.AtPrime P
  rw [Submodule.ne_bot_iff]
  refine ⟨algebraMap ℤ R 2, ?_, ?_⟩
  · rw [Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum]
    intro M
    have hM : M.asIdeal = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal M.isMaximal
    rw [hM, IsLocalization.AtPrime.to_map_mem_maximal_iff R P]
    simp [P]
  · exact (map_ne_zero_iff (algebraMap ℤ R)
      (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)).mpr (by norm_num)

/-- Active non-field instantiation of Olberding's theorem on $\mathbb{Z}_{(2)}$: applying
`PaperLib.IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime` to
`PaperLib.Int.dimensionLEOne_localizationAtPrime_two`,
`PaperLib.IsBezout.valuationRing_atMaximalSpectrum`, and
`PaperLib.Int.jacobson_bot_localizationAtPrime_two_ne_bot` recovers `IsBezout` on
$\mathbb{Z}_{(2)}$. -/
theorem Int.olberding_isBezout_localizationAtPrime_two :
    IsBezout (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) := by
  have hP : (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal.IsPrime :=
    (MaximalSpectrum.intSpanPrime Int.prime_two).isMaximal.isPrime
  exact @IsBezout.of_dimensionLEOne_of_jacobson_ne_bot_of_valuationRing_atPrime
    (Localization.AtPrime (MaximalSpectrum.intSpanPrime Int.prime_two).asIdeal) _ _
    Int.dimensionLEOne_localizationAtPrime_two
    IsBezout.valuationRing_atMaximalSpectrum
    Int.jacobson_bot_localizationAtPrime_two_ne_bot

end SharpnessWitness

end PaperLib
