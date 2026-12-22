module

public import PaperLib.NumberTheory.Cyclotomic.ScaledStrata
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.NumberTheory.Padics.PadicCircle.Hensel

/-!
# Special Orthogonal Groups, $p$-adic Valuations, and Orbits over $\mathbb{Z}/p^r\mathbb{Z}$

This module develops truncated $p$-adic valuations on $\mathbb{Z}/p^r\mathbb{Z}$ and
$(\mathbb{Z}/p^r\mathbb{Z})^2$, primitive scaling decompositions
$\mathbf{x} = p^{v_{\mathbf{x}}} \tilde{\mathbf{x}}$, quadratic norm circles $C_{j, r}$, the
parametrization and reduction homomorphism of $\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$, exact
group orders $|\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})| = p^{r-1}(p \pm 1)$ for odd primes $p$,
stabilizer cardinalities $|\mathrm{stab}_r(\mathbf{x})| = p^{v_{\mathbf{x}}}$, and orbit
classifications in both the $p \equiv 3 \pmod 4$ and $p \equiv 1 \pmod 4$ regimes.

## Main declarations

- `PaperLib.ZMod.padicVal`, `PaperLib.ZMod.padicVal_def`, `PaperLib.ZMod.padicVal_zero`,
  `PaperLib.ZMod.padicVal_le`, `PaperLib.ZMod.padicVal_lt_of_ne_zero`,
  `PaperLib.ZMod.le_padicVal_iff_dvd`, `PaperLib.ZMod.padicVal_eq_iff`,
  `PaperLib.ZMod.padicVal_eq_self_iff`, `PaperLib.ZMod.padicVal_primePowScale`:
  truncated $p$-adic valuation on $\mathbb{Z}/p^r\mathbb{Z}$.
- `PaperLib.ZMod.vecPadicVal`, `PaperLib.ZMod.vecPadicVal_def`, `PaperLib.ZMod.vecPadicVal_zero`,
  `PaperLib.ZMod.vecPadicVal_le`, `PaperLib.ZMod.vecPadicVal_lt_of_ne_zero`,
  `PaperLib.ZMod.vecPadicVal_eq_self_iff`, `PaperLib.ZMod.le_vecPadicVal_iff_dvd`,
  `PaperLib.ZMod.vecPadicVal_eq_zero_iff`:
  vector valuation on $(\mathbb{Z}/p^r\mathbb{Z})^2$.
- `PaperLib.ZMod.primePowScaleVec`, `PaperLib.ZMod.primPart`,
  `PaperLib.ZMod.primePowScaleVec_primPart`, `PaperLib.ZMod.vecPadicVal_primPart`,
  `PaperLib.ZMod.primPart_unique`, `PaperLib.ZMod.eq_vecPadicVal_of_primePowScaleVec_eq`:
  coordinatewise scaling and unique primitive decomposition.
- `PaperLib.ZMod.sqNorm`, `PaperLib.ZMod.sqNorm_mulVec_of_mem_specialOrthogonalGroup`,
  `PaperLib.ZMod.circleFinset`:
  quadratic norm and circles modulo $p^r$.
- `PaperLib.ZMod.so2EquivCircle`, `PaperLib.ZMod.so2_mul_comm`, `PaperLib.ZMod.so2Stabilizer`,
  `PaperLib.ZMod.so2Orbit`, `PaperLib.ZMod.card_so2Orbit_mul_card_so2Stabilizer`,
  `PaperLib.ZMod.vecPadicVal_mulVec_so2`, `PaperLib.ZMod.so2CastHom`,
  `PaperLib.ZMod.so2CastHom_surjective`, `PaperLib.ZMod.card_so2CastHom_ker`,
  `PaperLib.ZMod.mulVec_primePowScaleVec_so2CastHom`, `PaperLib.ZMod.so2Orbit_primePowScaleVec`:
  $\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$ parametrization, Hensel reduction, and group action.
- `PaperLib.ZMod.card_so2_prime_pow_of_mod_four_eq_three`,
  `PaperLib.ZMod.card_so2_prime_pow_of_mod_four_eq_one`, `PaperLib.ZMod.card_so2Stabilizer_eq`,
  `PaperLib.ZMod.so2Orbit_eq_image_circleFinset`,
  `PaperLib.ZMod.so2Orbit_eq_image_circleFinset_of_isUnit_sqNorm`,
  `PaperLib.ZMod.card_so2Orbit_of_mod_four_eq_three`,
  `PaperLib.ZMod.card_so2Orbit_of_mod_four_eq_three_real`,
  `PaperLib.ZMod.so2Orbit_eq_image_so2Orbit`,
  `PaperLib.ZMod.card_so2Orbit_of_mod_four_eq_one`,
  `PaperLib.ZMod.card_so2Orbit_of_mod_four_eq_one_real`:
  exact group orders, stabilizer sizes, and orbit classifications.

## References

- A. Iosevich and D. Koh, *Extension theorems for the Fourier transform associated with
  nondegenerate quadratic surfaces in vector spaces over finite fields*, Illinois J. Math. **52**
  (2008), no. 2, 611–628, `doi:10.1215/ijm/1248355353`.
- M. J. Greenberg, *Rational points in henselian discrete valuation rings*, Publ. Math. Inst.
  Hautes Études Sci. **31** (1966), 59–64, `doi:10.1007/bf02684802`.
- J.-P. Serre, *Local Fields*, Springer, New York, 1979, `doi:10.1007/978-1-4757-5673-9`.
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, Berlin, 1993,
  `doi:10.1007/978-3-662-02945-9`.
* Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham, Nguyen D. Phuong, *On a theorem of Mattila in
  the p-adic setting*, arXiv:2502.05818 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace PaperLib.ZMod

open _root_.ZMod

section PadicValuation

private lemma zmod_val_ne_zero {n : ℕ} {x : ZMod n} (hx : x ≠ 0) : x.val ≠ 0 := by
  cases n with
  | zero => exact Int.natAbs_ne_zero.mpr hx
  | succ m =>
    exact fun h ↦ hx (ZMod.val_injective (m + 1) (h.trans (ZMod.val_zero (n := m + 1)).symm))

private lemma zmod_pow_ne_one_of_ne_zero {p k : ℕ} {x : ZMod (p ^ k)} (hx : x ≠ 0) : p ≠ 1 := by
  intro h
  have hsub : Subsingleton (ZMod (p ^ k)) := by rw [h, one_pow]; infer_instance
  exact hx (@Subsingleton.elim _ hsub x 0)

/-- The truncated $p$-adic valuation of `x : ZMod (p ^ r)`, defined as `r` when `x = 0` and
`padicValNat p x.val` otherwise. -/
@[expose] def padicVal (p r : ℕ) (x : ZMod (p ^ r)) : ℕ :=
  if x = 0 then r else padicValNat p x.val

/-- Definitional expansion of `PaperLib.ZMod.padicVal`. -/
lemma padicVal_def (p r : ℕ) (x : ZMod (p ^ r)) :
    padicVal p r x = if x = 0 then r else padicValNat p x.val := rfl

/-- The truncated $p$-adic valuation of $0$ modulo $p^r$ is $r$. -/
@[simp, grind =]
theorem padicVal_zero (p r : ℕ) : padicVal p r 0 = r := by simp [padicVal_def]

/-- For any nonzero $x \in \mathbb{Z}/p^r\mathbb{Z}$, `PaperLib.ZMod.padicVal p r x < r`. -/
theorem padicVal_lt_of_ne_zero {p r : ℕ} {x : ZMod (p ^ r)} (hx : x ≠ 0) :
    padicVal p r x < r := by
  simp only [padicVal_def, hx, ↓reduceIte]
  have hx_val : x.val ≠ 0 := zmod_val_ne_zero hx
  by_cases hp : 1 < p
  · have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r (by omega)⟩
    have hpow_le : p ^ padicValNat p x.val ≤ x.val :=
      Nat.padicValNat_def (p := p) (n := x.val) ▸
        Nat.le_of_dvd (Nat.pos_of_ne_zero hx_val) (pow_multiplicity_dvd p x.val)
    exact (Nat.pow_lt_pow_iff_right hp).mp (lt_of_le_of_lt hpow_le x.val_lt)
  · have hp1 : p ≠ 1 := zmod_pow_ne_one_of_ne_zero hx
    have hp0 : p = 0 := by omega
    rcases eq_or_ne r 0 with rfl | hr0
    · have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact False.elim (hx (@Subsingleton.elim _ hsub x 0))
    · have hval : padicValNat p x.val = 0 := by
        rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd]
        intro h0; have h0' : 0 ∣ x.val := hp0 ▸ h0; rw [zero_dvd_iff] at h0'; exact hx_val h0'
      rw [hval]; exact Nat.pos_of_ne_zero hr0

/-- For any $x \in \mathbb{Z}/p^r\mathbb{Z}$, `PaperLib.ZMod.padicVal p r x ≤ r`. -/
theorem padicVal_le (p r : ℕ) (x : ZMod (p ^ r)) : padicVal p r x ≤ r := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (padicVal_lt_of_ne_zero hx).le

/-- Divisibility characterization of `PaperLib.ZMod.padicVal`: for $k \le r$,
`k ≤ PaperLib.ZMod.padicVal p r x ↔ p ^ k ∣ x.val`. -/
theorem le_padicVal_iff_dvd {p r k : ℕ} (hk : k ≤ r) (x : ZMod (p ^ r)) :
    k ≤ padicVal p r x ↔ p ^ k ∣ x.val := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hk]
  · simp only [padicVal_def, hx, ↓reduceIte, Nat.padicValNat_def,
      Nat.pow_dvd_iff_le_multiplicity (zmod_pow_ne_one_of_ne_zero hx) (zmod_val_ne_zero hx)]

/-- `PaperLib.ZMod.padicVal p r x = r` if and only if $x = 0$. -/
theorem padicVal_eq_self_iff {p r : ℕ} {x : ZMod (p ^ r)} : padicVal p r x = r ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (padicVal_lt_of_ne_zero hx).ne h, fun h ↦ h ▸ padicVal_zero p r⟩

/-- For $k < r$, `PaperLib.ZMod.padicVal p r x = k` if and only if $p^k \mid x.\mathrm{val}$ and
$p^{k+1} \nmid x.\mathrm{val}$. -/
theorem padicVal_eq_iff {p r k : ℕ} (hk : k < r) (x : ZMod (p ^ r)) :
    padicVal p r x = k ↔ p ^ k ∣ x.val ∧ ¬ p ^ (k + 1) ∣ x.val := by
  rw [← le_padicVal_iff_dvd hk.le x, ← le_padicVal_iff_dvd hk x]; omega

/-- For $p \ne 0$ and $v \le r$, scaling $u \in \mathbb{Z}/p^{r-v}\mathbb{Z}$ by $p^v$ shifts
its valuation by $v$. -/
theorem padicVal_primePowScale {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    (u : ZMod (p ^ (r - v))) :
    padicVal p r (primePowScale p r v u) = v + padicVal p (r - v) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [primePowScale_zero, padicVal_zero, padicVal_zero, Nat.add_sub_of_le hv]
  · have hsu : primePowScale p r v u ≠ 0 := fun h ↦
      hu (primePowScale_injective hv (h.trans (primePowScale_zero p r v).symm))
    have hp1 : 1 < p := by
      have hp0 := NeZero.ne p; have hp_ne1 := zmod_pow_ne_one_of_ne_zero hu; omega
    simp only [padicVal_def, hsu, hu, ↓reduceIte, val_primePowScale hv, Nat.padicValNat_def,
      multiplicity_base_pow_mul hp1 (zmod_val_ne_zero hu) v]
    omega

end PadicValuation

section VectorValuationAndScaling

/-- The vector $p$-adic valuation of `x : Fin 2 → ZMod (p ^ r)`, defined as the minimum of the
valuations of its two coordinates. -/
@[expose] def vecPadicVal (p r : ℕ) (x : Fin 2 → ZMod (p ^ r)) : ℕ :=
  min (padicVal p r (x 0)) (padicVal p r (x 1))

/-- Definitional expansion of `PaperLib.ZMod.vecPadicVal`. -/
lemma vecPadicVal_def (p r : ℕ) (x : Fin 2 → ZMod (p ^ r)) :
    vecPadicVal p r x = min (padicVal p r (x 0)) (padicVal p r (x 1)) := rfl

/-- The vector $p$-adic valuation of $\mathbf{0}$ modulo $p^r$ is $r$. -/
@[simp, grind =]
theorem vecPadicVal_zero (p r : ℕ) : vecPadicVal p r 0 = r := by simp [vecPadicVal_def]

/-- For any $\mathbf{x} \in (\mathbb{Z}/p^r\mathbb{Z})^2$,
`PaperLib.ZMod.vecPadicVal p r x ≤ r`. -/
theorem vecPadicVal_le (p r : ℕ) (x : Fin 2 → ZMod (p ^ r)) : vecPadicVal p r x ≤ r :=
  vecPadicVal_def p r x ▸ min_le_of_left_le (padicVal_le p r (x 0))

/-- For any nonzero vector $\mathbf{x} \in (\mathbb{Z}/p^r\mathbb{Z})^2$,
`PaperLib.ZMod.vecPadicVal p r x < r`. -/
theorem vecPadicVal_lt_of_ne_zero {p r : ℕ} {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    vecPadicVal p r x < r := by
  rw [vecPadicVal_def, min_lt_iff]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  exact hne.elim (fun h ↦ Or.inl (padicVal_lt_of_ne_zero h))
    (fun h ↦ Or.inr (padicVal_lt_of_ne_zero h))

/-- `PaperLib.ZMod.vecPadicVal p r x = r` if and only if $\mathbf{x} = \mathbf{0}$. -/
theorem vecPadicVal_eq_self_iff {p r : ℕ} {x : Fin 2 → ZMod (p ^ r)} :
    vecPadicVal p r x = r ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (vecPadicVal_lt_of_ne_zero hx).ne h,
    fun h ↦ h ▸ vecPadicVal_zero p r⟩

/-- Divisibility characterization of `PaperLib.ZMod.vecPadicVal`: for $k \le r$,
`k ≤ PaperLib.ZMod.vecPadicVal p r x ↔ ∀ i : Fin 2, p ^ k ∣ (x i).val`. -/
theorem le_vecPadicVal_iff_dvd {p r k : ℕ} (hk : k ≤ r) (x : Fin 2 → ZMod (p ^ r)) :
    k ≤ vecPadicVal p r x ↔ ∀ i : Fin 2, p ^ k ∣ (x i).val := by
  rw [vecPadicVal_def, le_min_iff, le_padicVal_iff_dvd hk, le_padicVal_iff_dvd hk,
    Fin.forall_fin_two]

/-- For $0 < r$, a vector $\mathbf{x} \in (\mathbb{Z}/p^r\mathbb{Z})^2$ is primitive
(`PaperLib.ZMod.vecPadicVal p r x = 0`) if and only if at least one coordinate is not divisible by
$p$. -/
theorem vecPadicVal_eq_zero_iff {p r : ℕ} (hr : 0 < r) (x : Fin 2 → ZMod (p ^ r)) :
    vecPadicVal p r x = 0 ↔ ∃ i : Fin 2, ¬ p ∣ (x i).val := by
  have h1 := le_vecPadicVal_iff_dvd (k := 1) hr x
  rw [pow_one] at h1
  refine ⟨fun hv ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra h; push Not at h; have hle := h1.mpr h; omega
  · by_contra h0; exact hi (h1.mp (Nat.one_le_iff_ne_zero.mpr h0) i)

/-- Coordinatewise prime-power scaling $\mu_{p^v} : (\mathbb{Z}/p^{r-v}\mathbb{Z})^2 \to
(\mathbb{Z}/p^r\mathbb{Z})^2$ sending $u$ to `fun i ↦ primePowScale p r v (u i)`. -/
@[expose] def primePowScaleVec (p r v : ℕ) (u : Fin 2 → ZMod (p ^ (r - v))) :
    Fin 2 → ZMod (p ^ r) :=
  fun i ↦ primePowScale p r v (u i)

/-- Definitional expansion of `PaperLib.ZMod.primePowScaleVec`. -/
lemma primePowScaleVec_def (p r v : ℕ) (u : Fin 2 → ZMod (p ^ (r - v))) :
    primePowScaleVec p r v u = fun i ↦ primePowScale p r v (u i) := rfl

/-- Coordinate evaluation of `PaperLib.ZMod.primePowScaleVec`. -/
@[grind =]
theorem primePowScaleVec_apply (p r v : ℕ) (u : Fin 2 → ZMod (p ^ (r - v))) (i : Fin 2) :
    primePowScaleVec p r v u i = primePowScale p r v (u i) := rfl

/-- `PaperLib.ZMod.primePowScaleVec p r v` maps $0$ to $0$. -/
@[simp]
theorem primePowScaleVec_zero (p r v : ℕ) : primePowScaleVec p r v 0 = 0 := by
  ext i; simp [primePowScaleVec_apply]

/-- At scale $v = 0$ with $p \ne 0$, `PaperLib.ZMod.primePowScaleVec p r 0` is the identity. -/
@[simp, grind =]
theorem primePowScaleVec_zero_scale (p r : ℕ) [NeZero p] (u : Fin 2 → ZMod (p ^ (r - 0))) :
    primePowScaleVec p r 0 u = u := by ext i; simp [primePowScaleVec_apply]

/-- Additivity of `PaperLib.ZMod.primePowScaleVec` for $p \ne 0$ and $v \le r$. -/
theorem primePowScaleVec_add {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    (u w : Fin 2 → ZMod (p ^ (r - v))) :
    primePowScaleVec p r v (u + w) = primePowScaleVec p r v u + primePowScaleVec p r v w := by
  ext i; simp only [primePowScaleVec_apply, Pi.add_apply]
  rw [← primePowScaleAddHom_apply hv, map_add, primePowScaleAddHom_apply,
    primePowScaleAddHom_apply]

/-- Subtraction preservation for `PaperLib.ZMod.primePowScaleVec` ($p \ne 0$, $v \le r$). -/
theorem primePowScaleVec_sub {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    (u w : Fin 2 → ZMod (p ^ (r - v))) :
    primePowScaleVec p r v (u - w) = primePowScaleVec p r v u - primePowScaleVec p r v w := by
  ext i; simp only [primePowScaleVec_apply, Pi.sub_apply]
  rw [← primePowScaleAddHom_apply hv, map_sub, primePowScaleAddHom_apply,
    primePowScaleAddHom_apply]

/-- Negation preservation for `PaperLib.ZMod.primePowScaleVec` ($p \ne 0$, $v \le r$). -/
theorem primePowScaleVec_neg {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    (u : Fin 2 → ZMod (p ^ (r - v))) :
    primePowScaleVec p r v (-u) = -primePowScaleVec p r v u := by
  ext i; simp only [primePowScaleVec_apply, Pi.neg_apply]
  rw [← primePowScaleAddHom_apply hv, map_neg, primePowScaleAddHom_apply]

/-- Injectivity of `PaperLib.ZMod.primePowScaleVec p r v` for $p \ne 0$ and $v \le r$. -/
theorem primePowScaleVec_injective {p r v : ℕ} [NeZero p] (hv : v ≤ r) :
    Function.Injective (primePowScaleVec p r v) :=
  fun _ _ h ↦ funext fun i ↦ primePowScale_injective hv (congrFun h i)

/-- For $p \ne 0$ and $v \le r$, scaling $u \in (\mathbb{Z}/p^{r-v}\mathbb{Z})^2$ by $p^v$
shifts `PaperLib.ZMod.vecPadicVal` by $v$. -/
theorem vecPadicVal_primePowScaleVec {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    (u : Fin 2 → ZMod (p ^ (r - v))) :
    vecPadicVal p r (primePowScaleVec p r v u) = v + vecPadicVal p (r - v) u := by
  simp only [vecPadicVal_def, primePowScaleVec_apply, padicVal_primePowScale hv,
    Nat.add_min_add_left]

/-- The primitive part $\tilde{\mathbf{x}} \in (\mathbb{Z}/p^{r - v_{\mathbf{x}}}\mathbb{Z})^2$
in the primitive scaling decomposition $\mathbf{x} = p^{v_{\mathbf{x}}} \tilde{\mathbf{x}}$. -/
@[expose] def primPart (p r : ℕ) (x : Fin 2 → ZMod (p ^ r)) :
    Fin 2 → ZMod (p ^ (r - vecPadicVal p r x)) :=
  fun i ↦ (((x i).val / p ^ vecPadicVal p r x : ℕ) : ZMod (p ^ (r - vecPadicVal p r x)))

/-- Definitional expansion of `PaperLib.ZMod.primPart`. -/
lemma primPart_def (p r : ℕ) (x : Fin 2 → ZMod (p ^ r)) :
    primPart p r x = fun i ↦
      (((x i).val / p ^ vecPadicVal p r x : ℕ) : ZMod (p ^ (r - vecPadicVal p r x))) := rfl

/-- Coordinate evaluation of `PaperLib.ZMod.primPart`. -/
@[grind =]
theorem primPart_apply (p r : ℕ) (x : Fin 2 → ZMod (p ^ r)) (i : Fin 2) :
    primPart p r x i =
      (((x i).val / p ^ vecPadicVal p r x : ℕ) : ZMod (p ^ (r - vecPadicVal p r x))) := rfl

/-- Primitive scaling reconstruction: for $p \ne 0$ and any $\mathbf{x}$,
`PaperLib.ZMod.primePowScaleVec p r (PaperLib.ZMod.vecPadicVal p r x)
(PaperLib.ZMod.primPart p r x) = x`. -/
theorem primePowScaleVec_primPart {p r : ℕ} [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    primePowScaleVec p r (vecPadicVal p r x) (primPart p r x) = x := by
  set v := vecPadicVal p r x
  have hv : v ≤ r := vecPadicVal_le p r x
  have hdvd : ∀ i : Fin 2, p ^ v ∣ (x i).val := (le_vecPadicVal_iff_dvd hv x).mp le_rfl
  have hps : p ^ v * p ^ (r - v) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hv]
  have hpr : NeZero (p ^ r) := ⟨pow_ne_zero r (NeZero.ne p)⟩
  ext i
  rw [primePowScaleVec_apply]
  apply ZMod.val_injective (p ^ r)
  rw [val_primePowScale hv, primPart_apply,
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hps.symm ▸ (x i).val_lt)),
    Nat.mul_div_cancel' (hdvd i)]

/-- For $p \ne 0$, `PaperLib.ZMod.primPart p r x` is primitive
(`PaperLib.ZMod.vecPadicVal` equal to $0$). -/
theorem vecPadicVal_primPart {p r : ℕ} [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    vecPadicVal p (r - vecPadicVal p r x) (primPart p r x) = 0 := by
  have hval := vecPadicVal_primePowScaleVec (vecPadicVal_le p r x) (primPart p r x)
  rw [primePowScaleVec_primPart] at hval; omega

/-- Uniqueness of the primitive part at valuation $v_{\mathbf{x}}$ for $p \ne 0$. -/
theorem primPart_unique {p r : ℕ} [NeZero p] {x : Fin 2 → ZMod (p ^ r)}
    {u : Fin 2 → ZMod (p ^ (r - vecPadicVal p r x))}
    (hu : primePowScaleVec p r (vecPadicVal p r x) u = x) : u = primPart p r x :=
  primePowScaleVec_injective (vecPadicVal_le p r x) (hu.trans (primePowScaleVec_primPart x).symm)

/-- Uniqueness of the scaling exponent in any primitive scaling representation
$\mathbf{x} = p^v \mathbf{u}$ ($v \le r$, $v_{\mathbf{u}} = 0$). -/
theorem eq_vecPadicVal_of_primePowScaleVec_eq {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    {u : Fin 2 → ZMod (p ^ (r - v))} (hu : vecPadicVal p (r - v) u = 0)
    {x : Fin 2 → ZMod (p ^ r)} (hx : primePowScaleVec p r v u = x) :
    v = vecPadicVal p r x := by
  have hval := vecPadicVal_primePowScaleVec hv u; rw [hx, hu, add_zero] at hval; exact hval.symm

end VectorValuationAndScaling

section QuadraticNormAndCircles

/-- The quadratic norm $\|x\| = x_0^2 + x_1^2$ on `Fin 2 → R` for a commutative ring `R`. -/
@[expose] def sqNorm {R : Type*} [CommRing R] (x : Fin 2 → R) : R := x 0 ^ 2 + x 1 ^ 2

/-- Definitional expansion of `PaperLib.ZMod.sqNorm`. -/
lemma sqNorm_def {R : Type*} [CommRing R] (x : Fin 2 → R) : sqNorm x = x 0 ^ 2 + x 1 ^ 2 := rfl

/-- Evaluation formula for `PaperLib.ZMod.sqNorm`. -/
@[grind =]
theorem sqNorm_apply {R : Type*} [CommRing R] (x : Fin 2 → R) : sqNorm x = x 0 ^ 2 + x 1 ^ 2 := rfl

/-- The quadratic norm of the zero vector is $0$. -/
@[simp]
theorem sqNorm_zero {R : Type*} [CommRing R] : sqNorm (0 : Fin 2 → R) = 0 := by
  simp [sqNorm_apply]

/-- Action by any matrix in `Matrix.specialOrthogonalGroup (Fin 2) R` preserves
`PaperLib.ZMod.sqNorm`. -/
theorem sqNorm_mulVec_of_mem_specialOrthogonalGroup {R : Type*} [CommRing R]
    {g : Matrix (Fin 2) (Fin 2) R} (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 2) R)
    (x : Fin 2 → R) : sqNorm (g *ᵥ x) = sqNorm x := by
  obtain ⟨h00, h01, hdet⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hg
  simp only [sqNorm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← h00, h01]
  have hid : (g 0 0 * x 0 + -(g 1 0) * x 1) ^ 2 + (g 1 0 * x 0 + g 0 0 * x 1) ^ 2 =
      (g 0 0 ^ 2 + (-(g 1 0)) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
  rw [hid, ← h01, hdet, one_mul]

/-- The circle $C_{j, r} = \{\mathbf{x} \in (\mathbb{Z}/p^r\mathbb{Z})^2 : \|\mathbf{x}\| = j\}$
of squared radius $j$ modulo $p^r$. -/
@[expose] def circleFinset (p r : ℕ) [NeZero p] (j : ZMod (p ^ r)) :
    Finset (Fin 2 → ZMod (p ^ r)) :=
  Finset.univ.filter fun x ↦ sqNorm x = j

/-- Definitional expansion of `PaperLib.ZMod.circleFinset`. -/
lemma circleFinset_def (p r : ℕ) [NeZero p] (j : ZMod (p ^ r)) :
    circleFinset p r j = Finset.univ.filter fun x ↦ sqNorm x = j := rfl

/-- Membership characterization for `PaperLib.ZMod.circleFinset`. -/
@[simp, grind =]
theorem mem_circleFinset_iff {p r : ℕ} [NeZero p] {j : ZMod (p ^ r)}
    {x : Fin 2 → ZMod (p ^ r)} : x ∈ circleFinset p r j ↔ sqNorm x = j := by
  rw [circleFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

end QuadraticNormAndCircles

section SpecialOrthogonalGroup

/-- Decidability of membership in `Matrix.specialOrthogonalGroup (Fin 2) R` over any commutative
ring with decidable equality. -/
scoped instance instDecidablePredMemSpecialOrthogonalGroupFinTwo
    {R : Type*} [CommRing R] [DecidableEq R] :
    DecidablePred (· ∈ Matrix.specialOrthogonalGroup (Fin 2) R) := fun M ↦
  decidable_of_iff (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 ∧ M 0 0 ^ 2 + M 0 1 ^ 2 = 1)
    Matrix.mem_specialOrthogonalGroup_fin_two_iff.symm

private lemma so2_matrix_mem {R : Type*} [CommRing R] {a b : R} (h : a ^ 2 + b ^ 2 = 1) :
    Matrix.of ![![a, -b], ![b, a]] ∈ Matrix.specialOrthogonalGroup (Fin 2) R := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp [h]

private lemma eq_so2_matrix_of_mem {R : Type*} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 2) R) :
    M = Matrix.of ![![M 0 0, -M 1 0], ![M 1 0, M 0 0]] := by
  obtain ⟨h00, h01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hM
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01]

/-- Canonical bijection between `Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))` and the
unit circle `PaperLib.ZMod.circleFinset p r 1` via $g \mapsto (g_{0,0}, g_{1,0})$. -/
@[expose] def so2EquivCircle (p r : ℕ) [NeZero p] :
    Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ≃ circleFinset p r 1 where
  toFun g := ⟨![g.val 0 0, g.val 1 0], by
    obtain ⟨_, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
    rw [mem_circleFinset_iff, sqNorm_apply]; simpa [h01] using hsq⟩
  invFun x := ⟨Matrix.of ![![x.val 0, -x.val 1], ![x.val 1, x.val 0]], by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    simpa [sqNorm_apply] using mem_circleFinset_iff.mp x.prop⟩
  left_inv g := by
    obtain ⟨h00, h01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01]
  right_inv x := by apply Subtype.ext; ext i; fin_cases i <;> simp

/-- Forward evaluation of `PaperLib.ZMod.so2EquivCircle`. -/
@[simp]
theorem so2EquivCircle_apply (p r : ℕ) [NeZero p]
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :
    (so2EquivCircle p r g).val = ![g.val 0 0, g.val 1 0] := rfl

/-- Inverse evaluation of `PaperLib.ZMod.so2EquivCircle`. -/
@[simp]
theorem so2EquivCircle_symm_apply (p r : ℕ) [NeZero p] (x : circleFinset p r 1) :
    ((so2EquivCircle p r).symm x).val =
      Matrix.of ![![x.val 0, -x.val 1], ![x.val 1, x.val 0]] := rfl

/-- For any $p \ne 0$, $|\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})| = |C_{1, r}|$. -/
theorem card_so2_eq_card_circleFinset (p r : ℕ) [NeZero p] :
    Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) =
      #(circleFinset p r 1) := by
  rw [Fintype.card_congr (so2EquivCircle p r), Fintype.card_coe]

/-- Multiplication in `Matrix.specialOrthogonalGroup (Fin 2) R` is commutative for any commutative
ring `R`. -/
theorem so2_mul_comm {R : Type*} [CommRing R]
    (g h : Matrix.specialOrthogonalGroup (Fin 2) R) : g * h = h * g := by
  obtain ⟨hg00, hg01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
  obtain ⟨hh00, hh01, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h.prop
  ext i j; simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [← hg00, hg01, ← hh00, hh01] <;> ring

/-- The stabilizer finset of `x : Fin 2 → ZMod (p ^ r)` under
`Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))`. -/
@[expose] def so2Stabilizer (p r : ℕ) [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :=
  Finset.univ.filter fun g ↦ g.val *ᵥ x = x

/-- Definitional expansion of `PaperLib.ZMod.so2Stabilizer`. -/
lemma so2Stabilizer_def (p r : ℕ) [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    so2Stabilizer p r x = Finset.univ.filter fun g ↦ g.val *ᵥ x = x := rfl

/-- Membership characterization for `PaperLib.ZMod.so2Stabilizer`. -/
@[simp, grind =]
theorem mem_so2Stabilizer_iff {p r : ℕ} [NeZero p] {x : Fin 2 → ZMod (p ^ r)}
    {g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))} :
    g ∈ so2Stabilizer p r x ↔ g.val *ᵥ x = x := by
  rw [so2Stabilizer_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- The orbit finset of `x : Fin 2 → ZMod (p ^ r)` under
`Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))`. -/
@[expose] def so2Orbit (p r : ℕ) [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    Finset (Fin 2 → ZMod (p ^ r)) :=
  Finset.univ.image fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦ g.val *ᵥ x

/-- Definitional expansion of `PaperLib.ZMod.so2Orbit`. -/
lemma so2Orbit_def (p r : ℕ) [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    so2Orbit p r x = Finset.univ.image
      fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦ g.val *ᵥ x := rfl

/-- Membership characterization for `PaperLib.ZMod.so2Orbit`. -/
@[grind =]
theorem mem_so2Orbit_iff {p r : ℕ} [NeZero p] {x y : Fin 2 → ZMod (p ^ r)} :
    y ∈ so2Orbit p r x ↔
      ∃ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)), g.val *ᵥ x = y := by
  rw [so2Orbit_def, Finset.mem_image]; simp

/-- Every orbit is contained in the circle of squared radius `PaperLib.ZMod.sqNorm x`. -/
theorem so2Orbit_subset_circleFinset {p r : ℕ} [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    so2Orbit p r x ⊆ circleFinset p r (sqNorm x) := by
  intro y hy; rcases mem_so2Orbit_iff.mp hy with ⟨g, rfl⟩
  rw [mem_circleFinset_iff]; exact sqNorm_mulVec_of_mem_specialOrthogonalGroup g.prop x

private lemma mulVec_so2_inv_mulVec {R : Type*} [CommRing R]
    (g : Matrix.specialOrthogonalGroup (Fin 2) R) (x : Fin 2 → R) :
    (g⁻¹ : Matrix.specialOrthogonalGroup (Fin 2) R).val *ᵥ (g.val *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
    Matrix.one_mulVec]

/-- Orbit-stabilizer identity for `Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))`
acting on $(\mathbb{Z}/p^r\mathbb{Z})^2$. -/
theorem card_so2Orbit_mul_card_so2Stabilizer {p r : ℕ} [NeZero p] (x : Fin 2 → ZMod (p ^ r)) :
    #(so2Orbit p r x) * #(so2Stabilizer p r x) =
      Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) := by
  classical
  let f : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) → Fin 2 → ZMod (p ^ r) :=
    (·.val *ᵥ x)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
    (t := so2Orbit p r x) (fun g _ ↦ mem_so2Orbit_iff.mpr ⟨g, rfl⟩)
  have hfib : ∀ y ∈ so2Orbit p r x,
      (Finset.univ.filter fun g ↦ f g = y).card = #(so2Stabilizer p r x) := by
    intro y hy; rcases mem_so2Orbit_iff.mp hy with ⟨g₀, rfl⟩
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro g hg; rw [Finset.mem_filter] at hg; rw [mem_so2Stabilizer_iff]
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, show g.val *ᵥ x = g₀.val *ᵥ x from hg.2,
        mulVec_so2_inv_mulVec]
    · intro h hh; rw [mem_so2Stabilizer_iff] at hh
      refine ⟨g₀ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left g₀ h⟩
      change (g₀ * h).val *ᵥ x = g₀.val *ᵥ x; rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hh]
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma vecPadicVal_le_mulVec {p r : ℕ} [NeZero p]
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ r))) (x : Fin 2 → ZMod (p ^ r)) :
    vecPadicVal p r x ≤ vecPadicVal p r (A *ᵥ x) := by
  set v := vecPadicVal p r x
  have hv : v ≤ r := vecPadicVal_le p r x
  have hx : ∀ j : Fin 2, p ^ v ∣ (x j).val := (le_vecPadicVal_iff_dvd hv x).mp le_rfl
  have hpr : p ^ v ∣ p ^ r := pow_dvd_pow p hv
  have hdvd_mul : ∀ (c z : ZMod (p ^ r)), p ^ v ∣ z.val → p ^ v ∣ (c * z).val := by
    rintro c z ⟨m, hm⟩
    have hcz : c * z = ((p ^ v * (c.val * m) : ℕ) : ZMod (p ^ r)) := by
      conv_lhs => rw [← c.natCast_zmod_val, ← z.natCast_zmod_val, hm]
      push_cast; ring
    rw [hcz, ZMod.val_natCast]; exact (Nat.dvd_mod_iff hpr).mpr (dvd_mul_right _ _)
  have hdvd_add : ∀ (a b : ZMod (p ^ r)), p ^ v ∣ a.val → p ^ v ∣ b.val → p ^ v ∣ (a + b).val :=
    fun a b ha hb ↦ ZMod.val_add a b ▸ (Nat.dvd_mod_iff hpr).mpr (Nat.dvd_add ha hb)
  refine (le_vecPadicVal_iff_dvd hv (A *ᵥ x)).mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact hdvd_add _ _ (hdvd_mul _ _ (hx 0)) (hdvd_mul _ _ (hx 1))

/-- The action of `Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))` preserves
`PaperLib.ZMod.vecPadicVal`. -/
theorem vecPadicVal_mulVec_so2 {p r : ℕ} [NeZero p]
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) (x : Fin 2 → ZMod (p ^ r)) :
    vecPadicVal p r (g.val *ᵥ x) = vecPadicVal p r x := by
  refine le_antisymm ?_ (vecPadicVal_le_mulVec g.val x)
  have hback := vecPadicVal_le_mulVec (g⁻¹).val (g.val *ᵥ x); rwa [mulVec_so2_inv_mulVec] at hback

/-- Reduction group homomorphism $\pi_{r, s} : \mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z}) \to^*
\mathrm{SO}_2(\mathbb{Z}/p^s\mathbb{Z})$ for $s \le r$. -/
@[expose] def so2CastHom (p r s : ℕ) (hs : s ≤ r) :
    Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) →*
      Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ s)) where
  toFun g := ⟨g.val.map (ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ s))), by
    obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨by simp [h00], by simp only [Matrix.map_apply, h01, map_neg],
      by simp only [Matrix.map_apply, ← map_pow, ← map_add, hsq, map_one]⟩⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [map_one, map_zero]
  map_mul' g h := by
    ext i j; simp only [Submonoid.coe_mul, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
      map_add, map_mul]

/-- Definitional expansion of `PaperLib.ZMod.so2CastHom`. -/
lemma so2CastHom_def (p r s : ℕ) (hs : s ≤ r)
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) :
    (so2CastHom p r s hs g).val = g.val.map (ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ s))) := rfl

/-- Entrywise evaluation formula for `PaperLib.ZMod.so2CastHom`. -/
@[grind =]
theorem so2CastHom_apply (p r s : ℕ) (hs : s ≤ r)
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) (i j : Fin 2) :
    (so2CastHom p r s hs g).val i j =
      ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ s)) (g.val i j) := rfl

/-- Scaling compatibility: $g \cdot (p^v u) = p^v (\pi_{r, r - v}(g) \cdot u)$ for $p \ne 0$
and $v \le r$. -/
theorem mulVec_primePowScaleVec_so2CastHom {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (u : Fin 2 → ZMod (p ^ (r - v))) :
    g.val *ᵥ primePowScaleVec p r v u =
      primePowScaleVec p r v ((so2CastHom p r (r - v) (Nat.sub_le r v) g).val *ᵥ u) := by
  have hmul : ∀ (a : ZMod (p ^ r)) (z : ZMod (p ^ (r - v))),
      a * primePowScale p r v z = primePowScale p r v
        (ZMod.castHom (pow_dvd_pow p (Nat.sub_le r v)) (ZMod (p ^ (r - v))) a * z) := by
    intro a z; rw [primePowScale_def, primePowScale_def]
    have ha_cast : ZMod.castHom (pow_dvd_pow p (Nat.sub_le r v)) (ZMod (p ^ (r - v))) a =
        (a.val : ZMod (p ^ (r - v))) := by conv_lhs => rw [← a.natCast_zmod_val, map_natCast]
    rw [ha_cast]
    have haz : ((a.val : ZMod (p ^ (r - v))) * z).val = (a.val * z.val) % p ^ (r - v) := by
      conv_lhs => rw [← z.natCast_zmod_val, ← Nat.cast_mul, ZMod.val_natCast]
    rw [haz]
    have hps : p ^ v * p ^ (r - v) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hv]
    have hmod : p ^ v * (a.val * z.val) =
        p ^ v * ((a.val * z.val) % p ^ (r - v)) + p ^ r * ((a.val * z.val) / p ^ (r - v)) := by
      conv_lhs => rw [← Nat.mod_add_div (a.val * z.val) (p ^ (r - v))]
      rw [mul_add, ← mul_assoc, hps]
    have hz : ((p ^ r * ((a.val * z.val) / p ^ (r - v)) : ℕ) : ZMod (p ^ r)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
    conv_lhs => rw [← a.natCast_zmod_val, ← Nat.cast_mul, mul_left_comm a.val (p ^ v) z.val,
      hmod, Nat.cast_add, hz, add_zero]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, primePowScaleVec_apply, so2CastHom_apply]
  have h0 := hmul (g.val i 0) (u 0); have h1 := hmul (g.val i 1) (u 1)
  rw [h0, h1, ← primePowScaleAddHom_apply hv, ← primePowScaleAddHom_apply hv, ← map_add,
    primePowScaleAddHom_apply]

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  fun h0 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h0))

private lemma castHom_val_eq_mod {p r s : ℕ} [NeZero p] (hsr : s ≤ r) {c : ZMod (p ^ r)}
    {c₀ : ZMod (p ^ s)} (hc : ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) c = c₀) :
    c.val % p ^ s = c₀.val := by
  have h1 : ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) c = (c.val : ZMod (p ^ s)) := by
    conv_lhs => rw [← c.natCast_zmod_val, map_natCast]
  rw [hc] at h1; have h2 := congrArg ZMod.val h1.symm; rwa [ZMod.val_natCast] at h2

private lemma so2_castHom_entry_eq {p r s : ℕ} (hsr : s ≤ r)
    {g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))}
    {g₀ : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ s))}
    (hg : so2CastHom p r s hsr g = g₀) (i : Fin 2) :
    ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) (g.val i 0) = g₀.val i 0 := by
  simpa [so2CastHom_apply] using
    congrArg (fun m : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ s)) ↦ m.val i 0) hg

private lemma mvJacobianMod_circle_rank {p s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hs1 : 1 ≤ s)
    (coord₀ : Fin 2 → ZMod (p ^ s)) (hsq_s : coord₀ 0 ^ 2 + coord₀ 1 ^ 2 = 1) :
    (mvJacobianMod p (fun _ : Fin 1 ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1)
      (fun i ↦ ((coord₀ i).val : ℤ))).rank = 1 := by
  let G : Fin 1 → MvPolynomial (Fin 2) ℤ := fun _ ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  let y : Fin 2 → ℤ := fun i ↦ ((coord₀ i).val : ℤ)
  refine le_antisymm ((mvJacobianMod p G y).rank_le_height.trans (by simp)) ?_
  have hp : p.Prime := Fact.out
  let πs : ZMod (p ^ s) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp2
  have hy01 : (y 0 : ZMod p) ≠ 0 ∨ (y 1 : ZMod p) ≠ 0 := by
    by_contra h; push Not at h
    have hcast := congrArg πs hsq_s
    have hπ : ∀ i : Fin 2, πs (coord₀ i) = (y i : ZMod p) := fun i ↦ by
      simp only [πs, y, Int.cast_natCast]
      conv_lhs => rw [← (coord₀ i).natCast_zmod_val, map_natCast]
    rw [map_add, map_pow, map_pow, map_one, hπ 0, hπ 1, h.1, h.2] at hcast
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hcast
    exact zero_ne_one hcast
  have hjac : ∀ j : Fin 2, mvJacobianMod p G y 0 j = 2 * (y j : ZMod p) := fun j ↦ by
    rw [mvJacobianMod_apply]; fin_cases j
    · simp [G, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    · simp [G, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, (mvJacobianMod p G y).mulVec (Pi.single j 1) 0 ≠ 0 := by
    rcases hy01 with hj0 | hj1
    · exact ⟨0, by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide), mul_one, mul_zero, add_zero, hjac 0]
        exact mul_ne_zero h2 hj0⟩
    · exact ⟨1, by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_eq_of_ne (by decide),
          Pi.single_eq_same, mul_zero, zero_add, mul_one, hjac 1]
        exact mul_ne_zero h2 hj1⟩
  have hne : LinearMap.range (mvJacobianMod p G y).mulVecLin ≠ ⊥ := by
    intro hbot
    have hmem : (mvJacobianMod p G y).mulVec (Pi.single j 1) ∈
        LinearMap.range (mvJacobianMod p G y).mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact hj (congrFun hmem 0)
  rw [← Matrix.finrank_range_mulVecLin]
  exact Submodule.one_le_finrank_iff.mpr hne

private lemma card_filter_so2CastHom_eq {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs1 : 1 ≤ s) (hsr : s ≤ r) (g₀ : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ s))) :
    (Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
        so2CastHom p r s hsr g = g₀).card = p ^ (r - s) := by
  let G : Fin 1 → MvPolynomial (Fin 2) ℤ := fun _ ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  let coord₀ : Fin 2 → ZMod (p ^ s) := fun i ↦ g₀.val i 0
  let y : Fin 2 → ℤ := fun i ↦ ((coord₀ i).val : ℤ)
  have hsq_s : coord₀ 0 ^ 2 + coord₀ 1 ^ 2 = 1 := by
    obtain ⟨_, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g₀.prop
    simpa [coord₀, h01] using hsq
  have hy_eval : ∀ i : Fin 1, (MvPolynomial.eval y (G i) : ZMod (p ^ s)) = 0 := fun _ ↦ by
    simp only [G, y, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X]
    push_cast; simp only [ZMod.natCast_zmod_val, hsq_s, sub_self]
  have hcard := card_mvHenselLiftFinset_eq (m := 1) (n := 2) (p := p) (l := s) (k := r - s)
    hs1 G y hy_eval (mvJacobianMod_circle_rank hp2 hs1 coord₀ hsq_s)
  rw [show 2 - 1 = 1 by decide, mul_one] at hcard; rw [← hcard]
  have hps_mul : p ^ s * p ^ (r - s) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hsr]
  have hpow_eq : s + (r - s) = r := Nat.add_sub_of_le hsr
  have hcast_eq : ∀ z : ℤ, ((z : ZMod (p ^ (s + (r - s)))) = 0 ↔ (z : ZMod (p ^ r)) = 0) :=
    fun z ↦ by
      rw [← ZMod.ringEquivCongr_intCast (congrArg (p ^ ·) hpow_eq) z,
        (ZMod.ringEquivCongr (congrArg (p ^ ·) hpow_eq)).map_eq_zero_iff]
  refine Finset.card_bij
    (fun g _ j ↦ (((g.val j 0).val / p ^ s : ℕ) : ZMod (p ^ (r - s)))) ?_ ?_ ?_
  · intro g hg; rw [Finset.mem_filter] at hg
    have hfun : (fun j : Fin 2 ↦ y j + (p : ℤ) ^ s *
        ((((((g.val j 0).val / p ^ s : ℕ) : ZMod (p ^ (r - s)))).val : ℕ) : ℤ)) =
        fun j ↦ ((g.val j 0).val : ℤ) := funext fun j ↦ by
      have hdiv : (g.val j 0).val / p ^ s < p ^ (r - s) :=
        Nat.div_lt_of_lt_mul (hps_mul.symm ▸ (g.val j 0).val_lt)
      simp only [y, ZMod.val_natCast_of_lt hdiv]; norm_cast
      rw [← castHom_val_eq_mod hsr (so2_castHom_entry_eq hsr hg.2 j), Nat.mod_add_div]
    rw [mem_mvHenselLiftFinset_iff]; intro i
    rw [Fin.eq_zero i, hfun, hcast_eq]
    simp only [G, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X]
    push_cast; simp only [ZMod.natCast_zmod_val]
    obtain ⟨_, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
    rw [h01, neg_sq] at hsq; rw [hsq, sub_self]
  · intro g₁ hg₁ g₂ hg₂ heq; rw [Finset.mem_filter] at hg₁ hg₂
    have hcoord : ∀ j : Fin 2, g₁.val j 0 = g₂.val j 0 := fun j ↦ by
      have hq := congrArg ZMod.val (congrFun heq j)
      rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hps_mul.symm ▸ (g₁.val j 0).val_lt)),
        ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hps_mul.symm ▸ (g₂.val j 0).val_lt))] at hq
      apply ZMod.val_injective (p ^ r)
      rw [← Nat.mod_add_div (g₁.val j 0).val (p ^ s), ← Nat.mod_add_div (g₂.val j 0).val (p ^ s),
        castHom_val_eq_mod hsr (so2_castHom_entry_eq hsr hg₁.2 j),
        castHom_val_eq_mod hsr (so2_castHom_entry_eq hsr hg₂.2 j), hq]
    exact Subtype.ext (by rw [eq_so2_matrix_of_mem g₁.prop, eq_so2_matrix_of_mem g₂.prop,
      hcoord 0, hcoord 1])
  · intro z hz; rw [mem_mvHenselLiftFinset_iff] at hz; have hz0 := hz 0; rw [hcast_eq] at hz0
    let ab : Fin 2 → ZMod (p ^ r) := fun j ↦
      (((coord₀ j).val + p ^ s * (z j).val : ℕ) : ZMod (p ^ r))
    have hsq_r : ab 0 ^ 2 + ab 1 ^ 2 = 1 := sub_eq_zero.mp (by
      have hcast : ∀ j : Fin 2, ab j = ((y j + (p : ℤ) ^ s * (z j).val : ℤ) : ZMod (p ^ r)) :=
        fun j ↦ by simp [ab, y]
      simpa [G, hcast 0, hcast 1] using hz0)
    let g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) :=
      ⟨Matrix.of ![![ab 0, -ab 1], ![ab 1, ab 0]], so2_matrix_mem hsq_r⟩
    have hlt : ∀ j : Fin 2, (coord₀ j).val + p ^ s * (z j).val < p ^ r := fun j ↦ by
      calc (coord₀ j).val + p ^ s * (z j).val
          < p ^ s + p ^ s * (z j).val := Nat.add_lt_add_right (coord₀ j).val_lt _
        _ = p ^ s * ((z j).val + 1) := by ring
        _ ≤ p ^ s * p ^ (r - s) := Nat.mul_le_mul_left _ (z j).val_lt
        _ = p ^ r := hps_mul
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hπ : ∀ j : Fin 2,
          ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) (ab j) = coord₀ j := fun j ↦ by
        simp only [ab, Nat.cast_add, Nat.cast_mul, map_add, map_mul]
        have hpz : ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) ((p ^ s : ℕ) : ZMod (p ^ r)) =
            0 := by rw [map_natCast, ZMod.natCast_self]
        rw [map_natCast, ZMod.natCast_zmod_val, hpz, zero_mul, add_zero]
      apply Subtype.ext; rw [eq_so2_matrix_of_mem g₀.prop]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g, so2CastHom_apply, hπ 0, hπ 1, coord₀, map_neg]
    · have hps_pos : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s
      ext j; rw [show g.val j 0 = ab j by fin_cases j <;> simp [g],
        ZMod.val_natCast_of_lt (hlt j), Nat.add_mul_div_left _ _ hps_pos,
        Nat.div_eq_of_lt (coord₀ j).val_lt, zero_add, ZMod.natCast_zmod_val]

/-- For an odd prime $p$ and $1 \le s \le r$, `PaperLib.ZMod.so2CastHom p r s` is surjective. -/
theorem so2CastHom_surjective {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hs1 : 1 ≤ s)
    (hsr : s ≤ r) : Function.Surjective (so2CastHom p r s hsr) := fun g₀ ↦ by
  have hpos : 0 < (Finset.univ.filter fun g :
      Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦ so2CastHom p r s hsr g = g₀).card :=
    (card_filter_so2CastHom_eq hp2 hs1 hsr g₀).symm ▸ pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos; exact ⟨g, (Finset.mem_filter.mp hg).2⟩

/-- For an odd prime $p$ and $1 \le s \le r$,
`Fintype.card (so2CastHom p r s hsr).ker = p ^ (r - s)`. -/
theorem card_so2CastHom_ker {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hs1 : 1 ≤ s)
    (hsr : s ≤ r) : Fintype.card (so2CastHom p r s hsr).ker = p ^ (r - s) := by
  rw [Fintype.card_subtype]; simpa [MonoidHom.mem_ker] using card_filter_so2CastHom_eq hp2 hs1 hsr 1

/-- For an odd prime $p$ and $1 \le s \le r$,
$|\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})| = p^{r-s} |\mathrm{SO}_2(\mathbb{Z}/p^s\mathbb{Z})|$. -/
theorem card_so2_prime_pow_eq_mul {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hs1 : 1 ≤ s)
    (hsr : s ≤ r) :
    Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) =
      p ^ (r - s) * Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ s))) := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := so2CastHom p r s hsr)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ g₀ ∈ (Finset.univ : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ s)))),
      (Finset.univ.filter fun g ↦ so2CastHom p r s hsr g = g₀).card = p ^ (r - s) :=
    fun g₀ _ ↦ card_filter_so2CastHom_eq hp2 hs1 hsr g₀
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end SpecialOrthogonalGroup

section GroupOrder

private lemma card_circle_one_prime_eq_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #(circleFinset p 1 1) =
      1 + (p - (Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = -1).card) := by
  have hp : p.Prime := Fact.out
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let C : Finset (ZMod p × ZMod p) := Finset.univ.filter fun x ↦ x.1 ^ 2 + x.2 ^ 2 = 1
  have hC : #(circleFinset p 1 1) = #C := by
    refine Finset.card_bij (fun x _ ↦ (e (x 0), e (x 1))) ?_ ?_ ?_
    · intro x hx; rw [mem_circleFinset_iff, sqNorm_apply] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← map_pow, ← map_pow, ← map_add, hx, map_one]⟩
    · intro x₁ _ x₂ _ heq; ext i; fin_cases i
      · exact e.injective (congrArg Prod.fst heq)
      · exact e.injective (congrArg Prod.snd heq)
    · intro ⟨a, b⟩ hab; rw [Finset.mem_filter] at hab
      refine ⟨![e.symm a, e.symm b], mem_circleFinset_iff.mpr ?_, by simp⟩
      rw [sqNorm_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← map_pow, ← map_pow, ← map_add, hab.2, map_one]
  let C₀ : Finset (ZMod p × ZMod p) := C.erase (-1, 0)
  have hC_split : #C = 1 + #C₀ := by
    have := Finset.card_erase_add_one (by simp [C] : ((-1 : ZMod p), (0 : ZMod p)) ∈ C)
    dsimp only [C₀]; omega
  let U : Finset (ZMod p) := Finset.univ.filter fun t : ZMod p ↦ t ^ 2 ≠ -1
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp2
  have hne_add_one : ∀ a b : ZMod p, (a, b) ≠ (-1, 0) → a ^ 2 + b ^ 2 = 1 → a + 1 ≠ 0 := by
    intro a b hne hsq ha; have ha_eq : a = -1 := eq_neg_of_add_eq_zero_left ha
    rw [ha_eq, neg_sq] at hsq
    exact hne (Prod.ext ha_eq (sq_eq_zero_iff.mp (by linear_combination hsq)))
  have hbij : #C₀ = #U := by
    refine Finset.card_bij (fun x _ ↦ x.2 / (x.1 + 1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hx; rw [Finset.mem_erase, Finset.mem_filter] at hx
      have ha1 := hne_add_one a b hx.1 hx.2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ht ↦ ?_⟩
      have hb2 : b ^ 2 = 1 - a ^ 2 := eq_sub_of_add_eq' hx.2.2
      have hsum : 1 + (b / (a + 1)) ^ 2 = 2 / (a + 1) := by field_simp [ha1]; rw [hb2]; ring
      exact h2 ((div_eq_zero_iff.mp (by rw [← hsum, add_comm, ht, neg_add_cancel] :
        (2 : ZMod p) / (a + 1) = 0)).resolve_right ha1)
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq; rw [Finset.mem_erase, Finset.mem_filter] at h₁ h₂
      have ha₁ := hne_add_one a₁ b₁ h₁.1 h₁.2.2; have ha₂ := hne_add_one a₂ b₂ h₂.1 h₂.2.2
      set t := b₁ / (a₁ + 1)
      have ht2 : 1 + t ^ 2 ≠ 0 := by
        have hb1_sq : b₁ ^ 2 = 1 - a₁ ^ 2 := eq_sub_of_add_eq' h₁.2.2
        have hsum : 1 + t ^ 2 = 2 / (a₁ + 1) := by
          dsimp only [t]; field_simp [ha₁]; rw [hb1_sq]; ring
        rw [hsum]; exact div_ne_zero h2 ha₁
      have ha_rec : ∀ a b : ZMod p, a + 1 ≠ 0 → a ^ 2 + b ^ 2 = 1 → b / (a + 1) = t →
          a = (1 - t ^ 2) / (1 + t ^ 2) := fun a b ha hsq hbt ↦ by
        have hb : b = t * (a + 1) := by rw [← hbt, div_mul_cancel₀ b ha]
        rw [hb] at hsq
        have hlin : (1 + t ^ 2) * a = 1 - t ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination hsq : (a + 1) * ((1 + t ^ 2) * a - (1 - t ^ 2)) = 0)).resolve_left
          ha)
        exact eq_div_of_mul_eq ht2 (mul_comm a (1 + t ^ 2) ▸ hlin)
      have ha_eq := (ha_rec a₁ b₁ ha₁ h₁.2.2 rfl).trans (ha_rec a₂ b₂ ha₂ h₂.2.2 heq.symm).symm
      have hb_eq : b₁ = b₂ := by
        rw [← div_mul_cancel₀ b₁ ha₁, ← div_mul_cancel₀ b₂ ha₂]
        change t * (a₁ + 1) = (a₂, b₂).2 / ((a₂, b₂).1 + 1) * (a₂ + 1)
        rw [← heq, ha_eq]
      exact Prod.ext ha_eq hb_eq
    · intro t ht; rw [Finset.mem_filter] at ht
      have h1t : 1 + t ^ 2 ≠ 0 := fun h0 ↦ ht.2 (eq_neg_of_add_eq_zero_right h0)
      let a : ZMod p := (1 - t ^ 2) / (1 + t ^ 2); let b : ZMod p := (2 * t) / (1 + t ^ 2)
      have ha1 : a + 1 ≠ 0 := by
        have hsum : a + 1 = 2 / (1 + t ^ 2) := by dsimp only [a]; field_simp [h1t]; ring
        rw [hsum]; exact div_ne_zero h2 h1t
      refine ⟨(a, b), Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · intro heq; have ha_m1 : a = -1 := congrArg Prod.fst heq
        exact ha1 (by rw [ha_m1, neg_add_cancel])
      · dsimp only [a, b]; field_simp [h1t]; ring
      · dsimp only [a, b]; field_simp [h1t, ha1]
        rw [show 1 - t ^ 2 + (1 + t ^ 2) = 2 by ring, mul_div_cancel_left₀ t h2]
  have hU_compl : #U + (Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = -1).card = p := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun t : ZMod p ↦ t ^ 2 = -1)
    simp only [Finset.card_univ, ZMod.card] at hcard
    change (Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = -1).card + #U = p at hcard; omega
  rw [hC, hC_split, hbij]; omega

/-- For a prime $p \equiv 3 \pmod 4$ and $r \ge 1$,
$|\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})| = p^{r - 1} (p + 1)$. -/
theorem card_so2_prime_pow_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) :
    Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) =
      p ^ (r - 1) * (p + 1) := by
  have hp2 : p ≠ 2 := by omega
  have hbase : Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ 1))) = p + 1 := by
    rw [card_so2_eq_card_circleFinset, card_circle_one_prime_eq_sub hp2]
    have hnone : (Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = -1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht; rw [Finset.mem_filter] at ht
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨t, by rw [← pow_two, ht.2]⟩) hp4
    rw [hnone, Finset.card_empty, Nat.sub_zero, add_comm]
  rw [card_so2_prime_pow_eq_mul hp2 le_rfl hr, hbase]

/-- For a prime $p \equiv 1 \pmod 4$ and $r \ge 1$,
$|\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})| = p^{r - 1} (p - 1)$. -/
theorem card_so2_prime_pow_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) :
    Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) =
      p ^ (r - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hbase : Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ 1))) = p - 1 := by
    rw [card_so2_eq_card_circleFinset, card_circle_one_prime_eq_sub hp2]
    obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    have hi2 : i ^ 2 = -1 := by rw [pow_two, ← hi]
    have hi_ne : i ≠ -i := fun heq ↦ by
      have hi0 : i = 0 :=
        (mul_eq_zero.mp (by linear_combination heq : (2 : ZMod p) * i = 0)).resolve_left
          (two_ne_zero_zmod hp hp2)
      rw [hi0, zero_pow (by decide)] at hi2
      exact (zero_ne_one (neg_eq_iff_eq_neg.mp hi2.symm ▸ by norm_num : (0 : ZMod p) = 1)).elim
    have hroots : (Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = -1) = {i, -i} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hi2, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hroots, Finset.card_pair hi_ne]; omega
  rw [card_so2_prime_pow_eq_mul hp2 le_rfl hr, hbase]

end GroupOrder

section StabilizersAndOrbits

private lemma castHom_prime_pow_ne_zero_of_not_dvd {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {z : ZMod (p ^ s)} (hz : ¬ p ∣ z.val) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ≠ 0 := by
  intro h0
  have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = (z.val : ZMod p) := by
    conv_lhs => rw [← z.natCast_zmod_val, map_natCast]
  rw [h1] at h0
  exact hz ((ZMod.natCast_eq_zero_iff z.val p).mp h0)

private lemma so2Stabilizer_eq_singleton_of_vecPadicVal_eq_zero {p s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hs : 1 ≤ s) {x : Fin 2 → ZMod (p ^ s)} (hx : vecPadicVal p s x = 0) :
    so2Stabilizer p s x = {1} := by
  have hp : p.Prime := Fact.out
  ext g; rw [mem_so2Stabilizer_iff, Finset.mem_singleton]
  refine ⟨fun hg ↦ ?_, fun h1 ↦ by subst h1; simp⟩
  let a : ZMod (p ^ s) := g.val 0 0; let b : ZMod (p ^ s) := g.val 1 0
  have hg_mat : g.val = Matrix.of ![![a, -b], ![b, a]] := eq_so2_matrix_of_mem g.prop
  obtain ⟨_, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
  have hab : a ^ 2 + b ^ 2 = 1 := by simpa [a, b, h01] using hsq
  have hgx0 : a * x 0 - b * x 1 = x 0 := by
    simpa [hg_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using congrFun hg 0
  have hgx1 : b * x 0 + a * x 1 = x 1 := by
    simpa [hg_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hg 1
  let u : ZMod (p ^ s) := a - 1
  have hu0 : u * x 0 - b * x 1 = 0 := by linear_combination hgx0
  have hu1 : b * x 0 + u * x 1 = 0 := by linear_combination hgx1
  let j : ZMod (p ^ s) := sqNorm x
  have hj_u : j * u = 0 := by
    dsimp only [j]; rw [sqNorm_apply]; linear_combination x 0 * hu0 + x 1 * hu1
  have hj_b : j * b = 0 := by
    dsimp only [j]; rw [sqNorm_apply]; linear_combination x 0 * hu1 - x 1 * hu0
  have hub_eq : u = 0 ∧ b = 0 := by
    by_cases hj_unit : IsUnit j
    · exact ⟨hj_unit.mul_right_eq_zero.mp hj_u, hj_unit.mul_right_eq_zero.mp hj_b⟩
    · let π : ZMod (p ^ s) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      have hπj : π j = 0 := by
        by_contra h0
        exact hj_unit ((isUnit_iff_castHom_prime_pow hp hs j).mpr (isUnit_iff_ne_zero.mpr h0))
      have hx01 : π (x 0) ≠ 0 ∨ π (x 1) ≠ 0 := by
        obtain ⟨i, hi⟩ := (vecPadicVal_eq_zero_iff hs x).mp hx
        fin_cases i
        · exact Or.inl (castHom_prime_pow_ne_zero_of_not_dvd hs hi)
        · exact Or.inr (castHom_prime_pow_ne_zero_of_not_dvd hs hi)
      have hπx0 : π (x 0) ≠ 0 := by
        intro h0
        have h1_zero : π (x 1) ^ 2 = 0 := by
          have hsum := hπj
          simp only [j, sqNorm_apply, map_add, map_pow, h0, zero_pow (by decide : 2 ≠ 0),
            zero_add] at hsum
          exact hsum
        exact hx01.elim (fun h ↦ h h0) (fun h ↦ h (sq_eq_zero_iff.mp h1_zero))
      have hx0_unit : IsUnit (x 0) :=
        (isUnit_iff_castHom_prime_pow hp hs (x 0)).mpr (isUnit_iff_ne_zero.mpr hπx0)
      have hub_quad : u * (j * u + 2 * x 0 ^ 2) = 0 := by
        dsimp only [j, u] at *; rw [sqNorm_apply]
        linear_combination x 0 ^ 2 * hab - (b * x 0 - (a - 1) * x 1) * hu1
      have hcoeff_unit : IsUnit (j * u + 2 * x 0 ^ 2) := by
        rw [isUnit_iff_castHom_prime_pow hp hs, isUnit_iff_ne_zero, map_add, map_mul, map_mul,
          map_pow, map_ofNat, hπj, zero_mul, zero_add]
        exact mul_ne_zero (two_ne_zero_zmod hp hp2) (pow_ne_zero 2 hπx0)
      have hu_eq : u = 0 := hcoeff_unit.mul_left_eq_zero.mp hub_quad
      exact ⟨hu_eq, hx0_unit.mul_left_eq_zero.mp (by linear_combination hu1 - x 1 * hu_eq)⟩
  apply Subtype.ext; rw [hg_mat, sub_eq_zero.mp hub_eq.1, hub_eq.2]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Stabilizer cardinality formula ( (a)): for an odd prime $p$
and $\mathbf{x} \ne \mathbf{0}$ in $(\mathbb{Z}/p^r\mathbb{Z})^2$,
`#(PaperLib.ZMod.so2Stabilizer p r x) = p ^ PaperLib.ZMod.vecPadicVal p r x`. -/
theorem card_so2Stabilizer_eq {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) : #(so2Stabilizer p r x) = p ^ vecPadicVal p r x := by
  set v := vecPadicVal p r x
  have hv_lt : v < r := vecPadicVal_lt_of_ne_zero hx
  have hs1 : 1 ≤ r - v := by omega
  have hstab : so2Stabilizer p r x =
      Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
        so2CastHom p r (r - v) (Nat.sub_le r v) g = 1 := by
    ext g; rw [mem_so2Stabilizer_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    have hmul : g.val *ᵥ x = primePowScaleVec p r v
        ((so2CastHom p r (r - v) (Nat.sub_le r v) g).val *ᵥ primPart p r x) := by
      conv_lhs => rw [← primePowScaleVec_primPart x]
      exact mulVec_primePowScaleVec_so2CastHom hv_lt.le g (primPart p r x)
    have hprim := so2Stabilizer_eq_singleton_of_vecPadicVal_eq_zero hp2 hs1 (vecPadicVal_primPart x)
    refine ⟨fun hgx ↦ ?_, fun hker ↦ by
      rw [hmul, hker, Submonoid.coe_one, Matrix.one_mulVec, primePowScaleVec_primPart]⟩
    rw [hmul] at hgx
    have hmem := mem_so2Stabilizer_iff.mpr
      (primePowScaleVec_injective hv_lt.le (hgx.trans (primePowScaleVec_primPart x).symm))
    rwa [hprim, Finset.mem_singleton] at hmem
  rw [hstab]
  have hker := card_so2CastHom_ker (p := p) (r := r) (s := r - v) hp2 hs1 (Nat.sub_le r v)
  rw [Fintype.card_subtype] at hker
  simpa [MonoidHom.mem_ker, show r - (r - v) = v by omega] using hker

/-- Scaling equivariance for orbits: for an odd prime $p$, $v < r$, and any
$u : \mathrm{Fin}\, 2 \to \mathbb{Z}/p^{r-v}\mathbb{Z}$,
`PaperLib.ZMod.so2Orbit p r (PaperLib.ZMod.primePowScaleVec p r v u)` equals
`(PaperLib.ZMod.so2Orbit p (r - v) u).image (PaperLib.ZMod.primePowScaleVec p r v)`. -/
theorem so2Orbit_primePowScaleVec {p r v : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hv : v < r)
    (u : Fin 2 → ZMod (p ^ (r - v))) :
    so2Orbit p r (primePowScaleVec p r v u) =
      (so2Orbit p (r - v) u).image (primePowScaleVec p r v) := by
  have hs1 : 1 ≤ r - v := by omega
  ext y; simp only [mem_so2Orbit_iff, Finset.mem_image]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(so2CastHom p r (r - v) (Nat.sub_le r v) g).val *ᵥ u,
      ⟨so2CastHom p r (r - v) (Nat.sub_le r v) g, rfl⟩,
      (mulVec_primePowScaleVec_so2CastHom hv.le g u).symm⟩
  · rintro ⟨y', ⟨g₀, rfl⟩, rfl⟩
    obtain ⟨g, rfl⟩ := so2CastHom_surjective hp2 hs1 (Nat.sub_le r v) g₀
    exact ⟨g, mulVec_primePowScaleVec_so2CastHom hv.le g u⟩

/-- Orbit scaling reduction ( (c)): for an odd prime $p$
and $\mathbf{x} \ne \mathbf{0}$ in $(\mathbb{Z}/p^r\mathbb{Z})^2$, `PaperLib.ZMod.so2Orbit p r x`
equals
`(PaperLib.ZMod.so2Orbit p (r - v) (PaperLib.ZMod.primPart p r x)).image
(PaperLib.ZMod.primePowScaleVec p r v)`
with $v = \mathrm{vecPadicVal}(p, r, \mathbf{x})$. -/
theorem so2Orbit_eq_image_so2Orbit {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    so2Orbit p r x =
      (so2Orbit p (r - vecPadicVal p r x) (primPart p r x)).image
        (primePowScaleVec p r (vecPadicVal p r x)) := by
  conv_lhs => rw [← primePowScaleVec_primPart x]
  exact so2Orbit_primePowScaleVec hp2 (vecPadicVal_lt_of_ne_zero hx) (primPart p r x)

/-- Whenever `sqNorm x` is a unit in $\mathbb{Z}/p^s\mathbb{Z}$, `so2Orbit p s x` equals the
full circle `circleFinset p s (sqNorm x)`. -/
theorem so2Orbit_eq_circleFinset_of_isUnit_sqNorm {p s : ℕ} [NeZero p]
    {x : Fin 2 → ZMod (p ^ s)} (hx : IsUnit (sqNorm x)) :
    so2Orbit p s x = circleFinset p s (sqNorm x) := by
  refine Finset.Subset.antisymm (so2Orbit_subset_circleFinset x) fun y hy ↦ ?_
  rw [mem_circleFinset_iff] at hy; rw [mem_so2Orbit_iff]
  set j := sqNorm x; let jinv : ZMod (p ^ s) := ↑(hx.unit⁻¹)
  have hj_inv : j * jinv = 1 := by dsimp only [jinv]; exact hx.mul_val_inv
  let a : ZMod (p ^ s) := jinv * (x 0 * y 0 + x 1 * y 1)
  let b : ZMod (p ^ s) := jinv * (x 0 * y 1 - x 1 * y 0)
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    have hexp : a ^ 2 + b ^ 2 =
        jinv ^ 2 * ((x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2)) := by dsimp only [a, b]; ring
    rw [hexp, ← sqNorm_apply x, ← sqNorm_apply y, hy]
    calc jinv ^ 2 * (j * j) = (j * jinv) ^ 2 := by ring
      _ = 1 := by rw [hj_inv, one_pow]
  refine ⟨⟨Matrix.of ![![a, -b], ![b, a]], so2_matrix_mem hsq⟩, ?_⟩
  ext i; fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hj_inv] using
      (by dsimp only [a, b, j]; rw [sqNorm_apply]; ring : a * x 0 + -b * x 1 = (j * jinv) * y 0)
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hj_inv] using
      (by dsimp only [a, b, j]; rw [sqNorm_apply]; ring : b * x 0 + a * x 1 = (j * jinv) * y 1)

/-- Orbit characterization for any non-isotropic vector ($\|\tilde{\mathbf{x}}\|$ a unit):
`so2Orbit p r x` equals
`(circleFinset p (r - v) (sqNorm (primPart p r x))).image (primePowScaleVec p r v)`. -/
theorem so2Orbit_eq_image_circleFinset_of_isUnit_sqNorm {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) (hsq : IsUnit (sqNorm (primPart p r x))) :
    so2Orbit p r x =
      (circleFinset p (r - vecPadicVal p r x) (sqNorm (primPart p r x))).image
        (primePowScaleVec p r (vecPadicVal p r x)) := by
  rw [so2Orbit_eq_image_so2Orbit hp2 hx, so2Orbit_eq_circleFinset_of_isUnit_sqNorm hsq]

/-- Orbit classification for $p \equiv 3 \pmod 4$ ( (b)):
every nonzero vector has `so2Orbit p r x` equal to the scaled circle
$p^{v_{\mathbf{x}}} C_{\|\tilde{\mathbf{x}}\|, r - v_{\mathbf{x}}}$. -/
theorem so2Orbit_eq_image_circleFinset {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    so2Orbit p r x =
      (circleFinset p (r - vecPadicVal p r x) (sqNorm (primPart p r x))).image
        (primePowScaleVec p r (vecPadicVal p r x)) := by
  have hp : p.Prime := Fact.out
  set v := vecPadicVal p r x
  have hv_lt : v < r := vecPadicVal_lt_of_ne_zero hx
  have hs1 : 1 ≤ r - v := by omega
  let π : ZMod (p ^ (r - v)) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hunit : IsUnit (sqNorm (primPart p r x)) := by
    rw [isUnit_iff_castHom_prime_pow hp hs1, isUnit_iff_ne_zero]; intro h0
    have hsq_p : π (primPart p r x 0) ^ 2 = -(π (primPart p r x 1)) ^ 2 := by
      simp only [sqNorm_apply, map_add, map_pow] at h0; exact eq_neg_of_add_eq_zero_left h0
    obtain ⟨i, hi⟩ := (vecPadicVal_eq_zero_iff hs1 (primPart p r x)).mp (vecPadicVal_primPart x)
    fin_cases i
    · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq
        (castHom_prime_pow_ne_zero_of_not_dvd hs1 hi) hsq_p hp4
    · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq'
        (castHom_prime_pow_ne_zero_of_not_dvd hs1 hi) hsq_p hp4
  exact so2Orbit_eq_image_circleFinset_of_isUnit_sqNorm (by omega) hx hunit

private lemma card_so2Orbit_of_card_so2 {p r k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hso2 : Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) = p ^ (r - 1) * k)
    {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    #(so2Orbit p r x) = p ^ (r - vecPadicVal p r x - 1) * k := by
  set v := vecPadicVal p r x; have hv_lt : v < r := vecPadicVal_lt_of_ne_zero hx
  have hmul := card_so2Orbit_mul_card_so2Stabilizer x
  rw [card_so2Stabilizer_eq hp2 hx, hso2] at hmul
  rw [show p ^ (r - 1) = p ^ (r - v - 1) * p ^ v by rw [← pow_add]; congr 1; omega,
    mul_right_comm] at hmul
  exact Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos v) hmul

/-- Exact orbit cardinality for $p \equiv 3 \pmod 4$ ( (b)):
`#(so2Orbit p r x) = p ^ (r - vecPadicVal p r x - 1) * (p + 1)`. -/
theorem card_so2Orbit_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hr : 1 ≤ r) {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    #(so2Orbit p r x) = p ^ (r - vecPadicVal p r x - 1) * (p + 1) :=
  card_so2Orbit_of_card_so2 (by omega) (card_so2_prime_pow_of_mod_four_eq_three hp4 hr) hx

private lemma real_pow_sub_one_mul {p r v : ℕ} (hp : p ≠ 0) (hv : v < r) (c : ℝ) :
    (p : ℝ) ^ (r - v - 1) * ((p : ℝ) + c) = (p : ℝ) ^ (r - v) * (1 + c * (p : ℝ)⁻¹) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  conv_rhs => rw [show r - v = (r - v - 1) + 1 by omega, pow_succ]
  field_simp [hp_ne]

/-- Real-valued orbit cardinality for $p \equiv 3 \pmod 4$:
`(#(so2Orbit p r x) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r x) * (1 + (p : ℝ)⁻¹)`. -/
theorem card_so2Orbit_of_mod_four_eq_three_real {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hr : 1 ≤ r) {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    (#(so2Orbit p r x) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r x) * (1 + (p : ℝ)⁻¹) := by
  rw [card_so2Orbit_of_mod_four_eq_three hp4 hr hx]; push_cast
  simpa using real_pow_sub_one_mul (Fact.out : p.Prime).ne_zero (vecPadicVal_lt_of_ne_zero hx) 1

/-- Exact orbit cardinality for $p \equiv 1 \pmod 4$ ( (c)):
`#(so2Orbit p r x) = p ^ (r - vecPadicVal p r x - 1) * (p - 1)`. -/
theorem card_so2Orbit_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hr : 1 ≤ r) {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    #(so2Orbit p r x) = p ^ (r - vecPadicVal p r x - 1) * (p - 1) :=
  card_so2Orbit_of_card_so2 (by omega) (card_so2_prime_pow_of_mod_four_eq_one hp4 hr) hx

/-- Real-valued orbit cardinality for $p \equiv 1 \pmod 4$:
`(#(so2Orbit p r x) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r x) * (1 - (p : ℝ)⁻¹)`. -/
theorem card_so2Orbit_of_mod_four_eq_one_real {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hr : 1 ≤ r) {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    (#(so2Orbit p r x) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r x) * (1 - (p : ℝ)⁻¹) := by
  rw [card_so2Orbit_of_mod_four_eq_one hp4 hr hx, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  simpa [sub_eq_add_neg] using
    real_pow_sub_one_mul (Fact.out : p.Prime).ne_zero (vecPadicVal_lt_of_ne_zero hx) (-1)

end StabilizersAndOrbits

section Witnesses

private lemma so2Orbit_ssubset_circleFinset_of_ne_zero {p r : ℕ} [NeZero p]
    {x : Fin 2 → ZMod (p ^ r)} (hsub : so2Orbit p r x ⊆ circleFinset p r 0) (hx : x ≠ 0) :
    so2Orbit p r x ⊂ circleFinset p r 0 ∧ #(so2Orbit p r x) < #(circleFinset p r 0) :=
  let h0_mem : (0 : Fin 2 → ZMod (p ^ r)) ∈ circleFinset p r 0 := by
    rw [mem_circleFinset_iff, sqNorm_zero]
  let h0_not : (0 : Fin 2 → ZMod (p ^ r)) ∉ so2Orbit p r x := fun hmem ↦ by
    rcases mem_so2Orbit_iff.mp hmem with ⟨g, hg⟩
    have hval := congrArg (vecPadicVal p r) hg
    rw [vecPadicVal_mulVec_so2, vecPadicVal_zero] at hval
    exact (vecPadicVal_lt_of_ne_zero hx).ne hval
  let hssub : so2Orbit p r x ⊂ circleFinset p r 0 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ h0_not (heq ▸ h0_mem)⟩
  ⟨hssub, Finset.card_lt_card hssub⟩

private theorem so2Orbit_mod_three_witness :
    let x : Fin 2 → ZMod (3 ^ 2) := ![3, 0]
    Nontrivial (ZMod (3 ^ 2)) ∧ x ≠ 0 ∧ vecPadicVal 3 2 x = 1 ∧
      Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (3 ^ 2))) = 12 ∧
      #(so2Stabilizer 3 2 x) = 3 ∧ #(so2Orbit 3 2 x) = 4 ∧
      so2Orbit 3 2 x = (circleFinset 3 1 1).image (primePowScaleVec 3 2 1) := by
  intro x
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx0 : x ≠ 0 := fun h ↦ (by decide : (3 : ZMod (3 ^ 2)) ≠ 0) (congrFun h 0)
  have hu : primePowScaleVec 3 2 1 ![1, 0] = x := by
    ext i; apply ZMod.val_injective (3 ^ 2)
    rw [primePowScaleVec_apply, val_primePowScale (by decide)]; fin_cases i
    · change 3 ^ 1 * (1 : ZMod (3 ^ (2 - 1))).val = (3 : ZMod (3 ^ 2)).val
      rw [ZMod.val_one]; decide
    · change 3 ^ 1 * (0 : ZMod (3 ^ (2 - 1))).val = (0 : ZMod (3 ^ 2)).val
      rw [ZMod.val_zero, ZMod.val_zero, mul_zero]
  have hv : vecPadicVal 3 2 x = 1 := by
    have h0 : padicVal 3 2 (x 0) = 1 :=
      (padicVal_eq_iff (p := 3) (r := 2) (k := 1) (by decide) (3 : ZMod (3 ^ 2))).mpr (by decide)
    rw [vecPadicVal_def, h0, show padicVal 3 2 (x 1) = 2 from padicVal_zero 3 2]; decide
  have hsq : sqNorm (![1, 0] : Fin 2 → ZMod (3 ^ (2 - 1))) = 1 := by rw [sqNorm_apply]; simp
  have horb_u : so2Orbit 3 (2 - 1) (![1, 0] : Fin 2 → ZMod (3 ^ (2 - 1))) = circleFinset 3 1 1 :=
    hsq ▸ so2Orbit_eq_circleFinset_of_isUnit_sqNorm (hsq.symm ▸ isUnit_one)
  have horb : so2Orbit 3 2 x = (circleFinset 3 1 1).image (primePowScaleVec 3 2 1) := by
    rw [← hu, @so2Orbit_primePowScaleVec 3 2 1 hp3 (by decide) (by decide), horb_u]
  refine ⟨⟨⟨0, 1, by decide⟩⟩, hx0, hv,
    @card_so2_prime_pow_of_mod_four_eq_three 3 2 hp3 (by decide) (by decide), ?_, ?_, horb⟩
  · have hstab := @card_so2Stabilizer_eq 3 2 hp3 (by decide) x hx0
    rw [hv, pow_one] at hstab; exact hstab
  · have hcard := @card_so2Orbit_of_mod_four_eq_three 3 2 hp3 (by decide) (by decide) x hx0
    rw [hv] at hcard; exact hcard

private theorem so2Orbit_mod_five_isotropic_witness :
    let x : Fin 2 → ZMod (5 ^ 2) := ![1, 7]
    Nontrivial (ZMod (5 ^ 2)) ∧ x ≠ 0 ∧ vecPadicVal 5 2 x = 0 ∧ sqNorm x = 0 ∧
      Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (5 ^ 2))) = 20 ∧
      #(so2Stabilizer 5 2 x) = 1 ∧ #(so2Orbit 5 2 x) = 20 ∧
      so2Orbit 5 2 x ⊂ circleFinset 5 2 0 ∧ #(so2Orbit 5 2 x) < #(circleFinset 5 2 0) := by
  intro x
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hx0 : x ≠ 0 := fun h ↦ (by decide : (1 : ZMod (5 ^ 2)) ≠ 0) (congrFun h 0)
  have hv : vecPadicVal 5 2 x = 0 :=
    (vecPadicVal_eq_zero_iff (p := 5) (r := 2) (by decide) x).mpr ⟨0, by decide⟩
  have hsq : sqNorm x = 0 := by rw [sqNorm_apply]; decide
  have hss := so2Orbit_ssubset_circleFinset_of_ne_zero (hsq ▸ so2Orbit_subset_circleFinset x) hx0
  refine ⟨⟨⟨0, 1, by decide⟩⟩, hx0, hv, hsq,
    @card_so2_prime_pow_of_mod_four_eq_one 5 2 hp5 (by decide) (by decide), ?_, ?_, hss.1, hss.2⟩
  · have hstab := @card_so2Stabilizer_eq 5 2 hp5 (by decide) x hx0
    rw [hv, pow_zero] at hstab; exact hstab
  · have hcard := @card_so2Orbit_of_mod_four_eq_one 5 2 hp5 (by decide) (by decide) x hx0
    rw [hv] at hcard; exact hcard

end Witnesses

end PaperLib.ZMod
