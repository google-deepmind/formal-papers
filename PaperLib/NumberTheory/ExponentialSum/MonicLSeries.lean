module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierEuler
public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Monic Polynomial $L$-Series, Twisted Euler Products, and Lagrange Polynomiality

This module develops generating $L$-series over monic polynomials in $(\mathbb{Z}/p\mathbb{Z})[X]$,
their formal Euler product and logarithmic-derivative (`PowerSeries.seqZeta`) representations for
completely multiplicative weights on monic polynomials, the next-coefficient additive-character
twist, the mixed multiplicative-additive character $L$-series associated to a split polynomial
$\prod_{a \in A} (X - a)$ and linear phase $b X$, its Lagrange-interpolation polynomiality when
$\chi \ne 1$ and $A$ is nonempty, and the Vieta reciprocal-root bound on $\mathbb{C}[X]$.

## Main declarations

- `ZMod.monicPolys`, `ZMod.mem_monicPolys`, `ZMod.card_monicPolys`, `ZMod.monicPolys_zero`,
  `ZMod.monicPolys_one`, `ZMod.monicIrredsLe`, `ZMod.mem_monicIrredsLe`: finite enumeration of
  monic polynomials of fixed degree and monic irreducible polynomials of bounded degree over
  $\mathbb{Z}/p\mathbb{Z}$.
- `ZMod.monicLSeries`, `ZMod.monicTraceSum`, `ZMod.monicLSeries_eq_seqZeta`,
  `ZMod.map_ratCast_seqZeta`: formal monic $L$-series and their `PowerSeries.seqZeta` Euler-product
  identities for multiplicative weights on monic polynomials.
- `ZMod.trivWeight`, `ZMod.trivWeight_mul`, `ZMod.monicLSeries_trivWeight_ne_zero`,
  `ZMod.monicLSeries_trivWeight_zero_mul`: additive next-coefficient twist and exact rational
  evaluations of its monic $L$-series for $c \ne 0$ and $c = 0$.
- `ZMod.mixedWeight`, `ZMod.mixedWeight_mul`, `ZMod.mixedLSeries`, `ZMod.coeff_zero_mixedLSeries`,
  `ZMod.coeff_one_mixedLSeries`, `ZMod.mixedLSeries_eq_seqZeta`,
  `ZMod.coeff_mixedLSeries_eq_zero`, `ZMod.mixedLPoly`, `ZMod.coeff_mixedLPoly`,
  `ZMod.natDegree_mixedLPoly_le`, `ZMod.coe_mixedLPoly_eq`, `ZMod.coe_mixedLPoly_zero_eq`: mixed
  multiplicative-additive character $L$-series and Lagrange-interpolation vanishing above degree
  $|A|$ (and at degree $|A|$ when $b = 0$).
- `Polynomial.coeff_one_prod_one_sub_C_mul_X`, `Polynomial.norm_coeff_one_le_of_roots_bound`:
  Vieta linear-coefficient identity and reciprocal-root norm bound on $\mathbb{C}[X]$.
- `ZMod.nonvacuity_coeff_mixedLSeries_mod_five`, `ZMod.coeff_mixedLSeries_one_singleton_ne_zero`,
  `ZMod.coeff_mixedLSeries_empty_zero_ne_zero`: concrete non-vacuity and hypothesis-necessity
  witnesses for `ZMod.coeff_mixedLSeries_eq_zero`.

## References

* A. Grebennikov, A. Sagdeev, A. Semchankau, A. Vasilevskii, *On the sequence $n! \bmod p$*,
  arXiv:2204.01153 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators PowerSeries

namespace ZMod

section MonicEnumeration

variable {p : ℕ} [Fact p.Prime]

private noncomputable def mkMonic (n : ℕ) (c : Fin n → ZMod p) : (ZMod p)[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private lemma coeff_mkMonic {n : ℕ} (c : Fin n → ZMod p) (k : ℕ) :
    (mkMonic n c).coeff k = if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  simp only [mkMonic, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · simp only [hlt, ↓reduceDIte, hlt.ne, ↓reduceIte, zero_add]
    rw [sum_eq_single ⟨k, hlt⟩ (fun i _ hi ↦ by simp [show k ≠ i.val from fun h ↦
      hi (Fin.ext h.symm)]) (fun h ↦ absurd (mem_univ _) h)]; simp
  · simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
    rw [sum_eq_zero fun i _ ↦ by simp [i.isLt.ne'], add_zero]
  · simp only [not_lt.mpr hgt.le, ↓reduceDIte, hgt.ne', ↓reduceIte, zero_add]
    exact sum_eq_zero fun i _ ↦ by simp [show k ≠ i.val by omega]

private lemma mkMonic_natDegree {n : ℕ} (c : Fin n → ZMod p) : (mkMonic n c).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_mkMonic]; simp [not_lt.mpr hk.le, hk.ne'])
    (le_natDegree_of_ne_zero (by rw [coeff_mkMonic]; simp))

private lemma mkMonic_monic {n : ℕ} (c : Fin n → ZMod p) : (mkMonic n c).Monic := by
  rw [Polynomial.Monic, leadingCoeff, mkMonic_natDegree, coeff_mkMonic]; simp

private lemma mkMonic_injective (n : ℕ) : Function.Injective (mkMonic (p := p) n) :=
  fun _ _ h ↦ funext fun ⟨k, hk⟩ ↦ by
    simpa only [coeff_mkMonic, hk, ↓reduceDIte] using congrArg (fun g : (ZMod p)[X] ↦ g.coeff k) h

private lemma mkMonic_coeff_eq_self {g : (ZMod p)[X]} {n : ℕ} (hm : g.Monic)
    (hd : g.natDegree = n) : mkMonic n (fun i : Fin n ↦ g.coeff i.val) = g := by
  ext k; rw [coeff_mkMonic]; split_ifs with hlt heq
  · rfl
  · rw [heq, ← hd, hm.coeff_natDegree]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The finite set of all monic polynomials in $(\mathbb{Z}/p\mathbb{Z})[X]$ of degree $n$. -/
noncomputable def monicPolys (n : ℕ) : Finset (ZMod p)[X] :=
  univ.image fun c : Fin n → ZMod p ↦ X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

lemma monicPolys_def (n : ℕ) :
    monicPolys (p := p) n =
      univ.image fun c : Fin n → ZMod p ↦ X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ) := rfl

private lemma monicPolys_eq_image_mkMonic (n : ℕ) :
    monicPolys (p := p) n = univ.image (mkMonic (p := p) n) := rfl

@[simp, grind =]
theorem mem_monicPolys {n : ℕ} {g : (ZMod p)[X]} :
    g ∈ (monicPolys n : Finset (ZMod p)[X]) ↔ g.Monic ∧ g.natDegree = n := by
  simp only [monicPolys_eq_image_mkMonic, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ ⟨mkMonic_monic c, mkMonic_natDegree c⟩,
    fun ⟨hm, hd⟩ ↦ ⟨fun i ↦ g.coeff i, mkMonic_coeff_eq_self hm hd⟩⟩

@[simp, grind =]
theorem card_monicPolys (n : ℕ) : (monicPolys (p := p) n).card = p ^ n := by
  rw [monicPolys_eq_image_mkMonic, card_image_of_injective _ (mkMonic_injective n), card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

@[simp, grind =]
theorem monicPolys_zero : (monicPolys 0 : Finset (ZMod p)[X]) = {1} := by
  ext g; rw [mem_monicPolys, mem_singleton]
  exact ⟨fun ⟨hm, hd⟩ ↦ eq_one_of_monic_natDegree_zero hm hd,
    fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩

/-- Degree-one monic polynomials in $(\mathbb{Z}/p\mathbb{Z})[X]$ are precisely $X - C(x)$ for
$x \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem monicPolys_one :
    (monicPolys 1 : Finset (ZMod p)[X]) = univ.image (fun x : ZMod p ↦ X - C x) := by
  ext g; rw [mem_monicPolys, mem_image]
  refine ⟨fun ⟨hm, hd⟩ ↦ ⟨-g.coeff 0, mem_univ _, ?_⟩,
    fun ⟨x, _, hx⟩ ↦ hx ▸ ⟨monic_X_sub_C x, natDegree_X_sub_C x⟩⟩
  rw [← mkMonic_coeff_eq_self hm hd]; ext (_ | _ | k) <;> simp [mkMonic]

/-- The finite set of monic irreducible polynomials in $(\mathbb{Z}/p\mathbb{Z})[X]$ of degree at
most $n$. -/
noncomputable def monicIrredsLe (n : ℕ) : Finset (ZMod p)[X] :=
  let _ := Classical.propDecidable
  (Icc 1 n).biUnion fun k ↦ (monicPolys k).filter Irreducible

lemma monicIrredsLe_def (n : ℕ) :
    monicIrredsLe (p := p) n =
      let _ := Classical.propDecidable
      (Icc 1 n).biUnion fun k ↦ (monicPolys k).filter Irreducible := rfl

@[simp, grind =]
theorem mem_monicIrredsLe {n : ℕ} {q : (ZMod p)[X]} :
    q ∈ (monicIrredsLe n : Finset (ZMod p)[X]) ↔ q.Monic ∧ Irreducible q ∧ q.natDegree ≤ n := by
  classical
  rw [monicIrredsLe_def]
  simp only [mem_biUnion, mem_Icc, mem_filter, mem_monicPolys]
  exact ⟨fun ⟨_, ⟨_, hkn⟩, ⟨hm, hdeg⟩, hirr⟩ ↦ ⟨hm, hirr, hdeg ▸ hkn⟩, fun ⟨hm, hirr, hle⟩ ↦
    ⟨q.natDegree, ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr), hle⟩,
      ⟨hm, rfl⟩, hirr⟩⟩

@[simp, grind =]
theorem monicIrredsLe_zero : (monicIrredsLe 0 : Finset (ZMod p)[X]) = ∅ := by
  ext q; simp only [mem_monicIrredsLe, notMem_empty, iff_false, not_and]
  intro _ hirr hle
  exact absurd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)) (by omega)

end MonicEnumeration

/-! ### 2. General monic $L$-series and twisted `seqZeta` Euler product -/

section MonicEulerProduct

variable {p : ℕ} [Fact p.Prime]

private noncomputable def twistedEulerFactor (d : ℕ) (ζ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if d ∣ k then ζ ^ (k / d) else 0

private lemma coeff_twistedEulerFactor (d : ℕ) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (twistedEulerFactor d ζ) = if d ∣ k then ζ ^ (k / d) else 0 :=
  PowerSeries.coeff_mk k _

/-- Casting `PowerSeries.seqZeta` from $\mathbb{Q}\llbracket X\rrbracket$ to
$\mathbb{C}\llbracket X\rrbracket$ commutes with casting the trace sequence. -/
theorem map_ratCast_seqZeta (c : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ (c n : ℂ)) := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
  refine (PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
  have hode := congrArg (PowerSeries.map (Rat.castHom ℂ)) (PowerSeries.mk_succ_mul_seqZeta c)
  rw [map_mul, show PowerSeries.map (Rat.castHom ℂ) (d⁄dX (PowerSeries.seqZeta c)) =
      d⁄dX (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) by
      ext k; simp [PowerSeries.coeff_derivative],
    show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk fun n ↦ c (n + 1)) =
      PowerSeries.mk fun n ↦ (c (n + 1) : ℂ) by ext k; simp] at hode
  exact hode

private lemma twistedEulerFactor_eq_seqZeta {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    twistedEulerFactor d ζ =
      PowerSeries.seqZeta (fun n ↦ if d ∣ n then (d : ℂ) * ζ ^ (n / d) else 0) := by
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α ^ d = ζ := IsAlgClosed.exists_pow_nat_eq ζ hd
  have htw : twistedEulerFactor d ζ = PowerSeries.rescale α (PowerSeries.eulerFactor ℂ d) := by
    ext k; rw [coeff_twistedEulerFactor, PowerSeries.coeff_rescale, PowerSeries.coeff_eulerFactor]
    split_ifs with h <;> [rw [mul_one, ← hα, ← pow_mul, Nat.mul_div_cancel' h]; simp]
  rw [htw, ← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ d) =
      PowerSeries.eulerFactor ℂ d by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta hd, map_ratCast_seqZeta, PowerSeries.rescale_seqZeta]
  exact PowerSeries.seqZeta_congr fun n _ ↦ by
    split_ifs with h <;> [simp [← hα, ← pow_mul, Nat.mul_div_cancel' h, mul_comm]; simp]

private noncomputable def monicOn (T : Finset (ZMod p)[X]) (n : ℕ) : Finset (ZMod p)[X] := by
  classical exact (monicPolys n).filter fun g ↦ ∀ q, q.Monic → Irreducible q → q ∣ g → q ∈ T

private lemma mem_monicOn {T : Finset (ZMod p)[X]} {n : ℕ} {g : (ZMod p)[X]} :
    g ∈ monicOn T n ↔ g.Monic ∧ g.natDegree = n ∧
      ∀ q : (ZMod p)[X], q.Monic → Irreducible q → q ∣ g → q ∈ T := by
  classical simp only [monicOn, mem_filter, mem_monicPolys, and_assoc]

private lemma mul_divByMonic_of_dvd {a b : (ZMod p)[X]} (hb : b.Monic) (hdvd : b ∣ a) :
    b * (a /ₘ b) = a := by
  have h := modByMonic_add_div a b; rwa [(modByMonic_eq_zero_iff_dvd hb).mpr hdvd, zero_add] at h

private lemma coeff_prod_twistedEulerFactor_monic {w : (ZMod p)[X] → ℂ} (h1 : w 1 = 1)
    (hmul : ∀ g₁ g₂ : (ZMod p)[X], g₁.Monic → g₂.Monic → w (g₁ * g₂) = w g₁ * w g₂)
    (T : Finset (ZMod p)[X]) (hT : ∀ q ∈ T, q.Monic ∧ Irreducible q) :
    ∀ n : ℕ, PowerSeries.coeff n (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)) =
      ∑ g ∈ monicOn T n, w g := by
  classical
  have hpow : ∀ {q : (ZMod p)[X]}, q.Monic → ∀ m : ℕ, w (q ^ m) = (w q) ^ m := fun hq m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ m ih => rw [pow_succ, pow_succ, hmul _ _ (hq.pow m) hq, ih]
  induction T using Finset.induction with
  | empty =>
    intro n; rw [prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hs : monicOn (∅ : Finset (ZMod p)[X]) 0 = {1} := by
        ext g; rw [mem_monicOn, mem_singleton]
        exact ⟨fun ⟨hm, hd, _⟩ ↦ eq_one_of_monic_natDegree_zero hm hd, fun h ↦ h ▸
          ⟨monic_one, natDegree_one, fun _ _ hq hd ↦ absurd (isUnit_of_dvd_one hd) hq.not_isUnit⟩⟩
      simp [hs, h1]
    · have hs : monicOn (∅ : Finset (ZMod p)[X]) n = ∅ := by
        ext g; simp only [mem_monicOn, notMem_empty, iff_false, not_and]; intro hm hd hfa
        have hnu : ¬ IsUnit g := by
          rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hm.ne_zero, hd]; exact_mod_cast hn0
        obtain ⟨q₀, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
        have hlc : q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqi.ne_zero
        have hu : IsUnit (C q₀.leadingCoeff⁻¹ : (ZMod p)[X]) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
        exact hfa (C q₀.leadingCoeff⁻¹ * q₀)
          (by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc])
          ((associated_unit_mul_left q₀ _ hu).symm.irreducible hqi)
          ((associated_unit_mul_left q₀ _ hu).dvd_iff_dvd_left.mpr hqd)
      simp [hn0, hs]
  | insert q₀ T hq₀ ih =>
    intro n; have ⟨hq₀_m, hq₀_irr⟩ := hT q₀ (mem_insert_self _ _)
    have hq₀_pos : 0 < q₀.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq₀_irr)
    rw [prod_insert hq₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
        PowerSeries.coeff k (twistedEulerFactor q₀.natDegree (w q₀)) *
        PowerSeries.coeff l (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)))]
    simp_rw [coeff_twistedEulerFactor, ih fun q hq ↦ hT q (mem_insert_of_mem hq)]
    rw [show (∑ k ∈ range (n + 1),
        (if q₀.natDegree ∣ k then (w q₀) ^ (k / q₀.natDegree) else 0) *
          ∑ g ∈ monicOn T (n - k), w g) =
        ∑ k ∈ (range (n + 1)).filter (q₀.natDegree ∣ ·),
          ∑ g ∈ monicOn T (n - k), (w q₀) ^ (k / q₀.natDegree) * w g by
      rw [sum_filter]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_sum], sum_sigma']
    refine sum_nbij' (fun ⟨k, g'⟩ ↦ q₀ ^ (k / q₀.natDegree) * g')
      (fun g ↦ ⟨multiplicity q₀ g * q₀.natDegree, g /ₘ q₀ ^ multiplicity q₀ g⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, g'⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_monicOn] at h ⊢
      obtain ⟨⟨_, hk_dvd⟩, hg'm, hg'd, hg'f⟩ := h
      refine ⟨(hq₀_m.pow _).mul hg'm, by
        rw [(hq₀_m.pow _).natDegree_mul hg'm, natDegree_pow, hg'd, Nat.div_mul_cancel hk_dvd]
        omega, fun q hqm hqi hqd ↦ ?_⟩
      rcases hqi.prime.dvd_or_dvd hqd with h1 | h2
      · rw [eq_of_monic_of_associated hqm hq₀_m
          (hqi.associated_of_dvd hq₀_irr (hqi.prime.dvd_of_dvd_pow h1))]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (hg'f q hqm hqi h2)
    · intro g hg; simp only [mem_monicOn, mem_sigma, mem_filter, mem_range] at hg ⊢
      obtain ⟨hgm, hgd, hgf⟩ := hg; set e := multiplicity q₀ g
      have hfin := FiniteMultiplicity.of_not_isUnit hq₀_irr.not_isUnit hgm.ne_zero
      have hpm : (q₀ ^ e).Monic := hq₀_m.pow e
      have hmul_eq := mul_divByMonic_of_dvd hpm (pow_multiplicity_dvd q₀ g)
      have hg'm : (g /ₘ q₀ ^ e).Monic := by
        have hlc := congrArg leadingCoeff hmul_eq
        rwa [leadingCoeff_mul, hpm.leadingCoeff, one_mul, hgm.leadingCoeff] at hlc
      have hdeg_add : e * q₀.natDegree + (g /ₘ q₀ ^ e).natDegree = n := by
        have h := congrArg natDegree hmul_eq; rwa [hpm.natDegree_mul hg'm, natDegree_pow, hgd] at h
      have hndvd : ¬ q₀ ∣ g /ₘ q₀ ^ e := fun ⟨r, hr⟩ ↦ by
        have := hfin.le_multiplicity_of_pow_dvd ⟨r, by rw [← hmul_eq, hr, pow_succ]; ring⟩; omega
      exact ⟨⟨by omega, dvd_mul_left q₀.natDegree e⟩, hg'm, by omega, fun q hqm hqi hqd ↦
        (mem_insert.mp (hgf q hqm hqi
          (dvd_trans hqd ⟨q₀ ^ e, by rw [mul_comm, hmul_eq]⟩))).resolve_left fun h ↦
          hndvd (h ▸ hqd)⟩
    · rintro ⟨k, g'⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_monicOn] at h
      obtain ⟨⟨_, hk_dvd⟩, hg'm, _, hg'f⟩ := h; set m := k / q₀.natDegree
      have hfin := FiniteMultiplicity.of_not_isUnit hq₀_irr.not_isUnit
        ((hq₀_m.pow m).mul hg'm).ne_zero
      have hmult : multiplicity q₀ (q₀ ^ m * g') = m := le_antisymm (by
        by_contra hgt
        have hd := dvd_trans (pow_dvd_pow q₀ (by omega : m + 1 ≤ _))
          (pow_multiplicity_dvd q₀ (q₀ ^ m * g'))
        rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq₀_irr.ne_zero)] at hd
        exact hq₀ (hg'f q₀ hq₀_m hq₀_irr hd)) (hfin.le_multiplicity_of_pow_dvd ⟨g', rfl⟩)
      exact Sigma.ext (by dsimp only; rw [hmult, Nat.div_mul_cancel hk_dvd]) (heq_of_eq <| by
        dsimp only; rw [hmult]; exact mul_left_cancel₀ (hq₀_m.pow m).ne_zero
          (mul_divByMonic_of_dvd (hq₀_m.pow m) (dvd_mul_right (q₀ ^ m) g')))
    · intro g _; dsimp only; rw [Nat.mul_div_cancel _ hq₀_pos]
      exact mul_divByMonic_of_dvd (hq₀_m.pow _) (pow_multiplicity_dvd q₀ g)
    · rintro ⟨k, g'⟩ h; simp only [mem_sigma, mem_filter, mem_monicOn] at h
      dsimp only; rw [hmul _ _ (hq₀_m.pow _) h.2.1, hpow hq₀_m]

/-- Formal generating $L$-series $\sum_{n \ge 0} \bigl(\sum_{g \in \mathcal{M}_n} w(g)\bigr) X^n$
over monic polynomials in $(\mathbb{Z}/p\mathbb{Z})[X]$ associated to a weight $w$. -/
noncomputable def monicLSeries (w : (ZMod p)[X] → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ∑ g ∈ (monicPolys n : Finset (ZMod p)[X]), w g

lemma monicLSeries_def (w : (ZMod p)[X] → ℂ) :
    monicLSeries w = PowerSeries.mk fun n ↦ ∑ g ∈ (monicPolys n : Finset (ZMod p)[X]), w g := rfl

@[simp, grind =]
theorem coeff_monicLSeries (w : (ZMod p)[X] → ℂ) (n : ℕ) :
    PowerSeries.coeff n (monicLSeries w) = ∑ g ∈ (monicPolys n : Finset (ZMod p)[X]), w g :=
  PowerSeries.coeff_mk n _

/-- Constant term of `ZMod.monicLSeries`: `[X^0] monicLSeries w = w 1`. -/
theorem coeff_zero_monicLSeries (w : (ZMod p)[X] → ℂ) :
    PowerSeries.coeff 0 (monicLSeries w) = w 1 := by
  rw [coeff_monicLSeries, monicPolys_zero, sum_singleton]

/-- Irreducible-factor logarithmic-derivative trace sequence
$\sum_{\deg q \mid n} (\deg q) w(q)^{n / \deg q}$ over monic irreducibles in
$(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def monicTraceSum (w : (ZMod p)[X] → ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
    if q.natDegree ∣ n then (q.natDegree : ℂ) * (w q) ^ (n / q.natDegree) else 0

lemma monicTraceSum_def (w : (ZMod p)[X] → ℂ) (n : ℕ) :
    monicTraceSum w n = ∑ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
      if q.natDegree ∣ n then (q.natDegree : ℂ) * (w q) ^ (n / q.natDegree) else 0 := rfl

@[simp, grind =]
theorem monicTraceSum_zero (w : (ZMod p)[X] → ℂ) : monicTraceSum w 0 = 0 := by
  simp [monicTraceSum_def]

/-- **Monic Euler product identity**: for any weight $w : (\mathbb{Z}/p\mathbb{Z})[X] \to
\mathbb{C}$ satisfying $w(1) = 1$ and $w(g_1 g_2) = w(g_1) w(g_2)$ on monic polynomials,
`monicLSeries w` equals `PowerSeries.seqZeta (monicTraceSum w)`. -/
theorem monicLSeries_eq_seqZeta {w : (ZMod p)[X] → ℂ} (h1 : w 1 = 1)
    (hmul : ∀ g₁ g₂ : (ZMod p)[X], g₁.Monic → g₂.Monic → w (g₁ * g₂) = w g₁ * w g₂) :
    monicLSeries w = PowerSeries.seqZeta (monicTraceSum w) := by
  ext n; rw [coeff_monicLSeries]; set T : Finset (ZMod p)[X] := monicIrredsLe n
  have hT : ∀ q ∈ T, q.Monic ∧ Irreducible q := fun q hq ↦
    ⟨(mem_monicIrredsLe.mp hq).1, (mem_monicIrredsLe.mp hq).2.1⟩
  have hset : monicOn T n = monicPolys n := by
    ext g; simp only [mem_monicOn, mem_monicPolys]
    exact ⟨fun ⟨hm, hd, _⟩ ↦ ⟨hm, hd⟩, fun ⟨hm, hd⟩ ↦ ⟨hm, hd, fun q hqm hqi hqd ↦
      mem_monicIrredsLe.mpr ⟨hqm, hqi, (natDegree_le_of_dvd hqd hm.ne_zero).trans_eq hd⟩⟩⟩
  rw [← hset, ← coeff_prod_twistedEulerFactor_monic h1 hmul T hT n,
    show (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)) = PowerSeries.seqZeta (fun k ↦
      ∑ q ∈ T, if q.natDegree ∣ k then (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree) else 0) by
      rw [PowerSeries.seqZeta_sum]; exact prod_congr rfl fun q hq ↦
        twistedEulerFactor_eq_seqZeta
          (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hT q hq).2)) (w q)]
  refine coeff_seqZeta_eq_of_eq_le (N := n) (fun k hk1 hkn ↦ ?_) le_rfl
  rw [monicTraceSum_def]
  exact (sum_subset
    (fun q hq ↦ let ⟨hqm, hqi, hqd⟩ := mem_monicIrredsLe.mp hq
      mem_monicIrredsLe.mpr ⟨hqm, hqi, hqd.trans hkn⟩)
    (fun q hq hqnot ↦ by
      have hnd : ¬ q.natDegree ∣ k := fun hd ↦ hqnot (mem_monicIrredsLe.mpr
        ⟨(hT q hq).1, (hT q hq).2, Nat.le_of_dvd (by omega) hd⟩)
      simp [hnd])).symm

/-- Additive character twist $g \mapsto e_p(-c \cdot \mathrm{nextCoeff}(g))$ on
$(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def trivWeight (c : ZMod p) (g : (ZMod p)[X]) : ℂ :=
  (stdAddChar (c * (-g.nextCoeff)) : ℂ)

lemma trivWeight_def (c : ZMod p) (g : (ZMod p)[X]) :
    trivWeight c g = (stdAddChar (c * (-g.nextCoeff)) : ℂ) := rfl

@[simp, grind =]
theorem trivWeight_one (c : ZMod p) : trivWeight c 1 = 1 := by
  simp [trivWeight_def, nextCoeff]

@[simp, grind =]
theorem trivWeight_zero_left (g : (ZMod p)[X]) : trivWeight (0 : ZMod p) g = 1 := by
  simp [trivWeight_def]

/-- Multiplicativity of `ZMod.trivWeight` on monic polynomials. -/
theorem trivWeight_mul (c : ZMod p) {g₁ g₂ : (ZMod p)[X]}
    (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    trivWeight c (g₁ * g₂) = trivWeight c g₁ * trivWeight c g₂ := by
  simp only [trivWeight_def, h₁.nextCoeff_mul h₂, neg_add, mul_add]
  exact AddChar.map_add_eq_mul _ _ _

/-- For any nonzero frequency $c \in (\mathbb{Z}/p\mathbb{Z})^\times$, additive character
orthogonality on the next-to-leading coefficient collapses `monicLSeries (trivWeight c)` to $1$. -/
theorem monicLSeries_trivWeight_ne_zero {c : ZMod p} (hc : c ≠ 0) :
    monicLSeries (trivWeight c) = 1 := by
  ext n; rw [coeff_monicLSeries, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [monicPolys_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [monicPolys_eq_image_mkMonic, sum_image (fun _ _ _ _ h ↦ mkMonic_injective _ h)]
    have hterm : ∀ f : Fin (m + 1) → ZMod p, trivWeight c (mkMonic (m + 1) f) =
        ∏ i : Fin (m + 1), if i = Fin.last m then (stdAddChar ((-c) * f i) : ℂ) else 1 := by
      intro f
      rw [prod_ite_eq', ite_eq_left (mem_univ _), trivWeight_def,
        nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; omega),
        mkMonic_natDegree, Nat.add_sub_cancel, coeff_mkMonic, dite_eq_left (Nat.lt_succ_self m)]
      exact congrArg (fun z : ZMod p ↦ (stdAddChar z : ℂ))
        (by change c * -f (Fin.last m) = -c * f (Fin.last m); ring)
    rw [sum_congr rfl fun f _ ↦ hterm f,
      ← Fintype.prod_sum (fun i (y : ZMod p) ↦
        if i = Fin.last m then (stdAddChar ((-c) * y) : ℂ) else 1)]
    refine prod_eq_zero (mem_univ (Fin.last m)) ?_
    simp only [↓reduceIte, sum_stdAddChar_mul (-c), neg_eq_zero, hc]

/-- At zero frequency $c = 0$, `(monicLSeries (trivWeight 0)) * (1 - p X) = 1` in
$\mathbb{C}\llbracket X\rrbracket$. -/
theorem monicLSeries_trivWeight_zero_mul :
    monicLSeries (trivWeight (p := p) 0) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) = 1 := by
  have h1 : monicLSeries (trivWeight (p := p) 0) = twistedEulerFactor 1 (p : ℂ) := by
    ext n; rw [coeff_monicLSeries, coeff_twistedEulerFactor]; simp
  rw [h1, twistedEulerFactor_eq_seqZeta Nat.one_pos,
    show PowerSeries.seqZeta (fun n ↦ if 1 ∣ n then ((1 : ℕ) : ℂ) * (p : ℂ) ^ (n / 1) else 0) =
      PowerSeries.seqZeta (fun n ↦ (p : ℂ) ^ n) from PowerSeries.seqZeta_congr fun _ _ ↦ by simp]
  exact PowerSeries.seqZeta_geom_mul_one_sub (p : ℂ)

end MonicEulerProduct

/-! ### 3. Mixed character $L$-series and Lagrange-interpolation polynomiality -/

section MixedLSeries

variable {p : ℕ} [Fact p.Prime]

/-- Mixed multiplicative-additive polynomial weight
$\chi\bigl((-1)^{|A| \deg g} \prod_{a \in A} g(a)\bigr) \, e_p(-b \cdot \mathrm{nextCoeff}(g))$
on $(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def mixedWeight (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (b : ZMod p) (g : (ZMod p)[X]) : ℂ :=
  χ ((-1 : ZMod p) ^ (A.card * g.natDegree) * ∏ a ∈ A, g.eval a) *
    (stdAddChar (b * (-g.nextCoeff)) : ℂ)

lemma mixedWeight_def (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (b : ZMod p) (g : (ZMod p)[X]) :
    mixedWeight χ A b g =
      χ ((-1 : ZMod p) ^ (A.card * g.natDegree) * ∏ a ∈ A, g.eval a) *
        (stdAddChar (b * (-g.nextCoeff)) : ℂ) := rfl

@[simp, grind =]
theorem mixedWeight_one (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (b : ZMod p) :
    mixedWeight χ A b 1 = 1 := by
  simp [mixedWeight_def, nextCoeff]

/-- Multiplicativity of `ZMod.mixedWeight` on monic polynomials. -/
theorem mixedWeight_mul (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (b : ZMod p)
    {g₁ g₂ : (ZMod p)[X]} (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    mixedWeight χ A b (g₁ * g₂) = mixedWeight χ A b g₁ * mixedWeight χ A b g₂ := by
  simp only [mixedWeight_def, h₁.natDegree_mul h₂, mul_add, pow_add, eval_mul, prod_mul_distrib,
    h₁.nextCoeff_mul h₂, neg_add]
  have h1 : (-1 : ZMod p) ^ (A.card * g₁.natDegree) * (-1 : ZMod p) ^ (A.card * g₂.natDegree) *
      ((∏ x ∈ A, g₁.eval x) * ∏ x ∈ A, g₂.eval x) =
      ((-1 : ZMod p) ^ (A.card * g₁.natDegree) * ∏ x ∈ A, g₁.eval x) *
      ((-1 : ZMod p) ^ (A.card * g₂.natDegree) * ∏ x ∈ A, g₂.eval x) := by ring
  rw [h1, map_mul, AddChar.map_add_eq_mul]; ring

/-- Mixed character formal $L$-series $\sum_{n \ge 0} \bigl(\sum_{g \in \mathcal{M}_n}
w_{\chi, A, b}(g)\bigr) X^n \in \mathbb{C}\llbracket X\rrbracket$. -/
noncomputable def mixedLSeries (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (b : ZMod p) : PowerSeries ℂ :=
  monicLSeries (mixedWeight χ A b)

lemma mixedLSeries_def (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (b : ZMod p) :
    mixedLSeries χ A b = monicLSeries (mixedWeight χ A b) := rfl

@[simp, grind =]
theorem coeff_zero_mixedLSeries (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (b : ZMod p) :
    PowerSeries.coeff 0 (mixedLSeries χ A b) = 1 := by
  rw [mixedLSeries_def, coeff_zero_monicLSeries, mixedWeight_one]

/-- Linear coefficient of `ZMod.mixedLSeries`:
`[X^1] mixedLSeries χ A b = ∑ x, χ (∏ a ∈ A, (x - a)) * stdAddChar (b * x)`. -/
theorem coeff_one_mixedLSeries (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (b : ZMod p) :
    PowerSeries.coeff 1 (mixedLSeries χ A b) =
      ∑ x : ZMod p, χ (∏ a ∈ A, (x - a)) * (stdAddChar (b * x) : ℂ) := by
  rw [mixedLSeries_def, coeff_monicLSeries, monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) h]
  refine sum_congr rfl fun x _ ↦ ?_
  have hnext : (X - C x : (ZMod p)[X]).nextCoeff = -x := by
    rw [nextCoeff_of_natDegree_pos (by simp), natDegree_X_sub_C]; simp
  have hprod : (-1 : ZMod p) ^ (A.card * 1) * ∏ a ∈ A, (a - x) = ∏ a ∈ A, (x - a) := by
    rw [mul_one, ← prod_const, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ ↦ by ring
  simp only [mixedWeight_def, natDegree_X_sub_C, eval_sub, eval_X, eval_C, hprod, hnext, neg_neg]

/-- `PowerSeries.seqZeta` representation of `ZMod.mixedLSeries`. -/
theorem mixedLSeries_eq_seqZeta (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (b : ZMod p) :
    mixedLSeries χ A b = PowerSeries.seqZeta (monicTraceSum (mixedWeight χ A b)) :=
  monicLSeries_eq_seqZeta (mixedWeight_one χ A b) (fun _ _ h₁ h₂ ↦ mixedWeight_mul χ A b h₁ h₂)

private noncomputable def evalLowEquiv (A : Finset (ZMod p)) :
    (Fin A.card → ZMod p) ≃ (A → ZMod p) := by
  let f : (Fin A.card → ZMod p) → (A → ZMod p) :=
    fun c a ↦ (∑ i : Fin A.card, C (c i) * X ^ (i : ℕ)).eval a.val
  have hinj : Function.Injective f := fun c₁ c₂ h ↦ by
    set P : (ZMod p)[X] := ∑ i : Fin A.card, C (c₁ i - c₂ i) * X ^ (i : ℕ)
    have hPsub : P = (∑ i : Fin A.card, C (c₁ i) * X ^ (i : ℕ)) -
        (∑ i : Fin A.card, C (c₂ i) * X ^ (i : ℕ)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by rw [map_sub, sub_mul]
    have hP0 : P = 0 := by
      by_contra hne
      have hle : A.card ≤ P.natDegree := (card_le_card fun a ha ↦ by
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hPsub, eval_sub, sub_eq_zero]
        exact congrFun h ⟨a, ha⟩).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
      have hhi : ∀ k, A.card ≤ k → P.coeff k = 0 := fun k hk ↦ by
        simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
        exact sum_eq_zero fun j _ ↦ by simp [show k ≠ j.val by omega]
      exact leadingCoeff_ne_zero.mpr hne (hhi P.natDegree hle)
    ext i; have hi := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i.val) hP0
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hi
    rw [sum_eq_single i (fun j _ hj ↦ by simp [show i.val ≠ j.val from fun e ↦ hj (Fin.ext e.symm)])
      (fun hm ↦ absurd (mem_univ _) hm)] at hi; simpa [sub_eq_zero] using hi
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)

/-- **Lagrange-interpolation polynomiality**: for a nontrivial multiplicative character $\chi \ne 1$
and nonempty $A \subseteq \mathbb{Z}/p\mathbb{Z}$, the $n$-th coefficient of
`mixedLSeries χ A b` vanishes whenever $n > |A|$, and also at $n = |A|$ when $b = 0$. -/
theorem coeff_mixedLSeries_eq_zero {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (b : ZMod p) {n : ℕ}
    (hn : A.card < n ∨ (A.card = n ∧ b = 0)) : PowerSeries.coeff n (mixedLSeries χ A b) = 0 := by
  have hrle : A.card ≤ n := by rcases hn with h | ⟨h, _⟩ <;> omega
  have hnpos : 0 < n := by have := hA.card_pos; omega
  rw [mixedLSeries_def, coeff_monicLSeries, monicPolys_eq_image_mkMonic,
    sum_image (fun _ _ _ _ h ↦ mkMonic_injective n h)]
  set r := A.card
  let splitEquiv : (Fin r → ZMod p) × (Fin (n - r) → ZMod p) ≃ (Fin n → ZMod p) :=
    { toFun := fun ⟨c₁, c₂⟩ i ↦ if hi : i.val < r then c₁ ⟨i.val, hi⟩ else c₂ ⟨i.val - r, by omega⟩
      invFun := fun c ↦ (fun i ↦ c ⟨i.val, by omega⟩, fun j ↦ c ⟨r + j.val, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun j ↦ by simp [show ¬ r + j.val < r by omega])
      right_inv := fun c ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact congrArg c (Fin.ext (by change r + (i.val - r) = i.val; omega)) }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type_right]; refine sum_eq_zero fun c₂ _ ↦ ?_
  set polyHi : (ZMod p)[X] := X ^ n + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val)
  have hdecomp : ∀ c₁, mkMonic n (splitEquiv (c₁, c₂)) =
      polyHi + ∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ) := fun c₁ ↦ by
    have hsplit : ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) =
        (∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ)) + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val) := by
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hrle)), Fin.sum_univ_add]; congr 1
      · exact sum_congr rfl fun i _ ↦ by simp [splitEquiv, Fin.castAdd, i.isLt]
      · exact sum_congr rfl fun j _ ↦ by simp [splitEquiv, Fin.natAdd, show ¬ r +
          j.val < r by omega]
    rw [mkMonic, hsplit]; simp only [polyHi]; ring
  have hadd_const : ∃ t : ℂ, ∀ c₁ : Fin r → ZMod p,
      (stdAddChar (b * (-(mkMonic n (splitEquiv (c₁, c₂))).nextCoeff)) : ℂ) = t := by
    rcases hn with hlt | ⟨_, rfl⟩
    · refine ⟨(stdAddChar (b * (-c₂ ⟨n - 1 - r, by omega⟩)) : ℂ), fun c₁ ↦ ?_⟩
      rw [nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; exact hnpos),
        mkMonic_natDegree, coeff_mkMonic]
      simp [splitEquiv, show n - 1 < n by omega, show ¬ n - 1 < r by omega]
    · exact ⟨1, fun _ ↦ by simp⟩
  obtain ⟨t, ht⟩ := hadd_const
  have hfac : ∑ c₁, mixedWeight χ A b (mkMonic n (splitEquiv (c₁, c₂))) =
      χ ((-1 : ZMod p) ^ (r * n)) * t *
        ∑ c₁, χ (∏ a : A, (polyHi.eval a.val + evalLowEquiv A c₁ a)) := by
    rw [mul_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
    rw [mixedWeight_def, mkMonic_natDegree, ht c₁, map_mul,
      show ∏ a ∈ A, (mkMonic n (splitEquiv (c₁, c₂))).eval a =
        ∏ a : A, (polyHi.eval a.val + evalLowEquiv A c₁ a) by
        rw [← prod_coe_sort A]; exact prod_congr rfl fun a _ ↦ by rw [hdecomp c₁, eval_add]; rfl]
    ring
  have hshift : ∑ v : A → ZMod p, χ (∏ a : A, (polyHi.eval a.val + v a)) =
      ∑ v : A → ZMod p, χ (∏ a : A, v a) :=
    Equiv.sum_comp (Equiv.addLeft fun a : A ↦ polyHi.eval a.val) (fun v ↦ χ (∏ a : A, v a))
  rw [hfac, Equiv.sum_comp (evalLowEquiv A)
    (fun v : A → ZMod p ↦ χ (∏ a : A, (polyHi.eval a.val + v a))), hshift]
  simp_rw [map_prod, ← Fintype.prod_sum]; obtain ⟨a₀, ha₀⟩ := hA
  rw [prod_eq_zero (mem_univ (⟨a₀, ha₀⟩ : A)) (MulChar.sum_eq_zero_of_ne_one hχ), mul_zero]

/-- Truncated mixed character $L$-polynomial in $\mathbb{C}[X]$ up to degree `degBound`. -/
noncomputable def mixedLPoly (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (b : ZMod p) (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (mixedLSeries χ A b))

lemma mixedLPoly_def (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (b : ZMod p) (degBound : ℕ) :
    mixedLPoly χ A b degBound =
      ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (mixedLSeries χ A b)) := rfl

@[simp, grind =]
theorem coeff_mixedLPoly (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (b : ZMod p)
    (degBound k : ℕ) : (mixedLPoly χ A b degBound).coeff k =
      if k ≤ degBound then PowerSeries.coeff k (mixedLSeries χ A b) else 0 := by
  simp only [mixedLPoly_def, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range,
    Nat.lt_succ_iff]

/-- Degree bound `(mixedLPoly χ A b degBound).natDegree ≤ degBound`. -/
theorem natDegree_mixedLPoly_le (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (b : ZMod p) (degBound : ℕ) : (mixedLPoly χ A b degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by rw [coeff_mixedLPoly]; simp [not_le.mpr hk]

/-- For $\chi \ne 1$ and nonempty $A$, `mixedLPoly χ A b A.card` coerces in
$\mathbb{C}\llbracket X\rrbracket$ to the full `mixedLSeries χ A b`. -/
theorem coe_mixedLPoly_eq {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (b : ZMod p) :
    ((mixedLPoly χ A b A.card : ℂ[X]) : PowerSeries ℂ) = mixedLSeries χ A b := by
  ext n; rw [coeff_coe, coeff_mixedLPoly]; split_ifs with hle
  · rfl
  · exact (coeff_mixedLSeries_eq_zero hχ hA b (Or.inl (not_le.mp hle))).symm

/-- For $\chi \ne 1$, nonempty $A$, and $b = 0$, `mixedLPoly χ A 0 (A.card - 1)` coerces in
$\mathbb{C}\llbracket X\rrbracket$ to `mixedLSeries χ A 0`. -/
theorem coe_mixedLPoly_zero_eq {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ((mixedLPoly χ A 0 (A.card - 1) : ℂ[X]) : PowerSeries ℂ) = mixedLSeries χ A 0 := by
  ext n; rw [coeff_coe, coeff_mixedLPoly]; split_ifs with hle
  · rfl
  · have hge : A.card ≤ n := by have := hA.card_pos; omega
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact (coeff_mixedLSeries_eq_zero hχ hA 0 (Or.inr ⟨rfl, rfl⟩)).symm
    · exact (coeff_mixedLSeries_eq_zero hχ hA 0 (Or.inl hlt)).symm

end MixedLSeries

end ZMod

/-! ### 4. Vieta reciprocal-root bound on $\mathbb{C}[X]$ -/

namespace Polynomial

/-- Linear coefficient of a factored reciprocal-root polynomial
$\prod_{\alpha \in R} (1 - \alpha X)$ in $\mathbb{C}[X]$. -/
theorem coeff_one_prod_one_sub_C_mul_X (R : Multiset ℂ) :
    ((R.map fun α ↦ 1 - C α * X).prod : ℂ[X]).coeff 1 = -R.sum := by
  induction R using Multiset.induction with
  | empty => simp [coeff_one]
  | cons α S ih =>
    have h0 : ((S.map fun β ↦ 1 - C β * X).prod : ℂ[X]).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_multiset_prod,
        show (S.map fun β ↦ 1 - C β * X).map (eval 0) = Multiset.replicate S.card (1 : ℂ) by
          rw [Multiset.map_map, ← Multiset.map_const']
          exact Multiset.map_congr rfl fun _ _ ↦ by simp, Multiset.prod_replicate, one_pow]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sub_mul, one_mul, coeff_sub,
      show C α * X * (S.map fun β ↦ 1 - C β * X).prod =
        C α * ((S.map fun β ↦ 1 - C β * X).prod * X) by ring,
      coeff_C_mul, coeff_mul_X, h0, mul_one, ih]; ring

/-- **Reciprocal-root Vieta bound**: if $P \in \mathbb{C}[X]$ satisfies $P(0) = 1$,
$\deg P \le M$, and every reciprocal root $\omega \ne 0$ ($P(\omega^{-1}) = 0$) satisfies
$\|\omega\| \le B$ with $B \ge 0$, then $\|[X^1] P\| \le M B$. -/
theorem norm_coeff_one_le_of_roots_bound {P : ℂ[X]} {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hc0 : P.coeff 0 = 1) (hdeg : P.natDegree ≤ M)
    (hroots : ∀ ω : ℂ, ω ≠ 0 → P.eval ω⁻¹ = 0 → ‖ω‖ ≤ B) :
    ‖P.coeff 1‖ ≤ (M : ℝ) * B := by
  obtain ⟨R, hR_card, hR_ne, hR_prod⟩ := exists_multiset_one_sub_mul_X_eq hc0
  rw [show P.coeff 1 = -R.sum by rw [hR_prod, coeff_one_prod_one_sub_C_mul_X], norm_neg]
  have hsum : ‖R.sum‖ ≤ (R.map norm).sum := Multiset.induction_on R (by simp) fun z s ih ↦ by
    simpa only [Multiset.sum_cons, Multiset.map_cons] using
      (norm_add_le z s.sum).trans (add_le_add le_rfl ih)
  have hle : (R.map norm).sum ≤ (R.card : ℝ) * B := by
    have hmem : ∀ x ∈ R.map norm, x ≤ B := fun x hx ↦ by
      obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hx
      refine hroots ω (hR_ne ω hω) ?_
      rw [hR_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨1 - C ω * X, Multiset.mem_map_of_mem _ hω,
        by simp [mul_inv_cancel₀ (hR_ne ω hω)]⟩
    calc (R.map norm).sum ≤ (R.map norm).card • B := Multiset.sum_le_card_nsmul _ B hmem
      _ = (R.card : ℝ) * B := by rw [Multiset.card_map, nsmul_eq_mul]
  exact hsum.trans (hle.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hR_card.trans_le hdeg) hB))

end Polynomial

/-! ### 5. Non-vacuity and hypothesis-necessity witnesses -/

namespace ZMod

section Witnesses

private def legMod5 (x : ZMod 5) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1

/-- **Non-vacuity witness (`p = 5`, Legendre character, `A = {0, 1}`, `b = 0`)**: `mixedLSeries`
has nonzero linear coefficient `-1` while its quadratic coefficient vanishes by Lagrange
interpolation. -/
theorem nonvacuity_coeff_mixedLSeries_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ χ : MulChar (ZMod 5) ℂ, χ ≠ 1 ∧
      PowerSeries.coeff 1 (mixedLSeries χ ({0, 1} : Finset (ZMod 5)) 0) = -1 ∧
      PowerSeries.coeff 2 (mixedLSeries χ ({0, 1} : Finset (ZMod 5)) 0) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul5 : ∀ a b : ZMod 5, legMod5 (a * b) = legMod5 a * legMod5 b := by decide
  have hsum5 : ∑ x : ZMod 5, legMod5 (∏ a ∈ ({0, 1} : Finset (ZMod 5)), (x - a)) = -1 := by decide
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have hl2 : legMod5 2 = -1 := by decide
  let χ : MulChar (ZMod 5) ℂ :=
    { toFun := fun x ↦ (legMod5 x : ℂ)
      map_one' := by simp [legMod5]
      map_mul' := fun a b ↦ by rw [hmul5 a b, Int.cast_mul]
      map_nonunit' := fun a ha ↦ by
        have h0 : a = 0 := not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)
        simp [h0, legMod5] }
  have hχ : χ ≠ 1 := fun h ↦ by
    have h2 : χ 2 = (1 : MulChar (ZMod 5) ℂ) 2 := congrArg (fun ψ ↦ ψ 2) h
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h2ne)] at h2
    change (legMod5 2 : ℂ) = 1 at h2; rw [hl2] at h2; norm_num at h2
  refine ⟨χ, hχ, ?_,
    coeff_mixedLSeries_eq_zero hχ (by simp) 0 (Or.inr ⟨by decide, rfl⟩)⟩
  rw [coeff_one_mixedLSeries]
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
  calc ∑ x : ZMod 5, χ (∏ a ∈ ({0, 1} : Finset (ZMod 5)), (x - a))
      = ((∑ x : ZMod 5, legMod5 (∏ a ∈ ({0, 1} : Finset (ZMod 5)), (x - a)) : ℤ) : ℂ) := by
          push_cast; rfl
    _ = -1 := by rw [hsum5]; norm_num

/-- **Necessity of `χ ≠ 1` in `coeff_mixedLSeries_eq_zero`**: for `χ = 1`, `A = {0}`, and `b = 0`,
the degree-`|A|` (`n = 1`) coefficient of `mixedLSeries 1 {0} 0` equals `p - 1 ≠ 0`. -/
theorem coeff_mixedLSeries_one_singleton_ne_zero {p : ℕ} [Fact p.Prime] :
    PowerSeries.coeff 1 (mixedLSeries (1 : MulChar (ZMod p) ℂ) ({0} : Finset (ZMod p)) 0) =
      ((p - 1 : ℕ) : ℂ) ∧
    PowerSeries.coeff 1 (mixedLSeries (1 : MulChar (ZMod p) ℂ) ({0} : Finset (ZMod p)) 0) ≠ 0 := by
  have heq : PowerSeries.coeff 1
      (mixedLSeries (1 : MulChar (ZMod p) ℂ) ({0} : Finset (ZMod p)) 0) = ((p - 1 : ℕ) : ℂ) := by
    rw [coeff_one_mixedLSeries]
    simp only [prod_singleton, sub_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), MulChar.map_nonunit _ not_isUnit_zero,
      zero_add, sum_congr rfl fun x hx ↦
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  refine ⟨heq, ?_⟩
  rw [heq, Nat.cast_ne_zero]
  have hp := (Fact.out : p.Prime).two_le; omega

/-- **Necessity of `A.Nonempty` in `coeff_mixedLSeries_eq_zero`**: for `A = ∅` and `b = 0`, the
degree-`1` (`n = 1 > 0 = |∅|`) coefficient of `mixedLSeries χ ∅ 0` equals `p ≠ 0`. -/
theorem coeff_mixedLSeries_empty_zero_ne_zero {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    PowerSeries.coeff 1 (mixedLSeries χ (∅ : Finset (ZMod p)) 0) = (p : ℂ) ∧
    PowerSeries.coeff 1 (mixedLSeries χ (∅ : Finset (ZMod p)) 0) ≠ 0 := by
  have heq : PowerSeries.coeff 1 (mixedLSeries χ (∅ : Finset (ZMod p)) 0) = (p : ℂ) := by
    rw [coeff_one_mixedLSeries]
    simp [ZMod.card]
  exact ⟨heq, heq ▸ Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩

end Witnesses

end ZMod
