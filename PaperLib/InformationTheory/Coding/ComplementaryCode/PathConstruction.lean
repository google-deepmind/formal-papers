module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase

/-!
# Disjoint-Path Type-II ZCCS Base Construction and Single-Path Shift Cancellation

Building on `PaperLib.InformationTheory.Coding.ComplementaryCode.AperiodicCorrelation` and
`PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase`, this module establishes
single-path modular shift-orbit cancellation and constructs the multi-path MVF family
$F_\beta^{\alpha p^r + \delta}$ and matrix code family $\mathbf{C}$ from $k$ vertex-disjoint
Hamiltonian paths and $r$ isolated Walsh vertices over $\mathbb{Z}/q\mathbb{Z}$
($p, q \ge 2$, $p \mid q$), proving phase-offset invariance and zero-lag orthogonality.

## Main declarations

* `PaperLib.InformationTheory.bigEndianDigit_radixSplitEquiv_fst`,
  `PaperLib.InformationTheory.bigEndianDigit_radixSplitEquiv_snd`,
  `PaperLib.InformationTheory.sum_rootOfUnity_sub_mul_div_eq_zero`,
  `PaperLib.InformationTheory.sum_eq_zero_of_fin_orbit`: radix projection lemmas, subgroup-scaled
  root-of-unity vanishing, and finite $p$-orbit sum cancellation.
* `PaperLib.InformationTheory.exists_largest_path_diff_lt`,
  `PaperLib.InformationTheory.sum_pathMVF_shift_eq_zero`: largest differing vertex index along a
  Hamiltonian path with matched endpoints and single-path modular shift cancellation.
* `PaperLib.InformationTheory.multiPathBaseMVF`, `PaperLib.InformationTheory.multiPathMVF`,
  `PaperLib.InformationTheory.multiPathCode`: $k$-path plus $r$-Walsh multi-variable phase
  function $F_\beta^{\alpha p^r + \delta}$ and the resulting $p^{k+r}$-matrix code family of order
  $p^k \times p^{n+r}$.
* `PaperLib.InformationTheory.codeCrossCorr_multiPathCode_independent_of_offset`,
  `PaperLib.InformationTheory.codeCrossCorr_multiPathCode_zero_eq`: invariance of all matrix
  aperiodic correlations $\mathcal{C}(C_s, C_t)(\tau)$ under arbitrary row-dependent phase offsets
  $g(\boldsymbol{\beta})$ and zero-lag orthogonality $\mathcal{C}(C_s, C_t)(0) =
  p^{n+r} p^k \cdot \delta_{s, t}$.

## References

* Rajen Kumar, Prashant Kumar Srivastava, Sudhan Majhi, *A Construction of Arbitrarily Large
  Type-II $Z$ Complementary Code Set*, arXiv:2305.01290 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Orbit, Radix, and Single-Path Algebraic Helpers -/

section AlgebraicHelpers

/-- Upper $n$ radix digits of $I \in \{0, \dots, p^{n + r} - 1\}$ under
`PaperLib.InformationTheory.radixSplitEquiv`. -/
@[simp, grind =]
theorem bigEndianDigit_radixSplitEquiv_fst {p n r : ℕ} (hp : 0 < p)
    (I : Fin (p ^ (n + r))) (j : Fin n) :
    bigEndianDigit p n hp (radixSplitEquiv p n r hp I).1 j =
      bigEndianDigit p (n + r) hp I (Fin.castAdd r j) := by
  have hsym := bigEndianDigit_radixSplitEquiv_symm_castAdd p n r hp
    (radixSplitEquiv p n r hp I).1 (radixSplitEquiv p n r hp I).2 j
  rw [Equiv.symm_apply_apply] at hsym
  exact hsym.symm

/-- Lower $r$ radix digits of $I \in \{0, \dots, p^{n + r} - 1\}$ under
`PaperLib.InformationTheory.radixSplitEquiv`. -/
@[simp, grind =]
theorem bigEndianDigit_radixSplitEquiv_snd {p n r : ℕ} (hp : 0 < p)
    (I : Fin (p ^ (n + r))) (j : Fin r) :
    bigEndianDigit p r hp (radixSplitEquiv p n r hp I).2 j =
      bigEndianDigit p (n + r) hp I (Fin.natAdd n j) := by
  have hsym := bigEndianDigit_radixSplitEquiv_symm_natAdd p n r hp
    (radixSplitEquiv p n r hp I).1 (radixSplitEquiv p n r hp I).2 j
  rw [Equiv.symm_apply_apply] at hsym
  exact hsym.symm

/-- Vanishing of a $p$-term root-of-unity sum whose phase increments by
$-\frac{q}{p} k_{\mathbb{Z}}$ modulo $q$ with $p \nmid k_{\mathbb{Z}}$. -/
theorem sum_rootOfUnity_sub_mul_div_eq_zero {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p ∣ q) (baseDiff : ZMod q) {kZ : ℤ} (hk : ¬ ((p : ℤ) ∣ kZ))
    {f : Fin p → ZMod q}
    (hf : ∀ m : Fin p, f m =
      baseDiff - ((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) :
    ∑ m : Fin p, rootOfUnity q (by omega) (f m) = 0 := by
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  have hterm : ∀ m : Fin p,
      rootOfUnity q hqPos (f m) =
        rootOfUnity q hqPos baseDiff *
          rootOfUnity p hpPos (((-kZ : ℤ) : ZMod p) * ((m.val : ℕ) : ZMod p)) := by
    intro m
    rw [hf m]
    have harg : baseDiff - ((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q)) =
        baseDiff + ((q / p : ℕ) : ZMod q) * (((-kZ) * (m.val : ℤ) : ℤ) : ZMod q) := by
      push_cast
      ring
    rw [harg, rootOfUnity_add hqPos, rootOfUnity_mul_div hpPos hqPos hpq]
    congr 1
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun m _ ↦ hterm m), ← Finset.mul_sum]
  have hneg : ¬ ((p : ℤ) ∣ -kZ) := fun h ↦ hk (Int.dvd_neg.mp h)
  rw [sum_rootOfUnity_eq_zero hp hneg, mul_zero]

/-- Orbit-averaging cancellation on a finite set: if a $p$-element family of bijections on
$s$ has zero sum along every orbit $\sum_{m = 0}^{p - 1} f(\mathrm{act}_m(a)) = 0$, then
$\sum_{a \in s} f(a) = 0$. -/
theorem sum_eq_zero_of_fin_orbit {α : Type*} {p : ℕ}
    (hp : 0 < p) (s : Finset α) (f : α → ℂ) (act : Fin p → α → α)
    (hmem : ∀ m a, a ∈ s → act m a ∈ s)
    (hinj : ∀ m, Set.InjOn (act m) s)
    (horbit : ∀ a ∈ s, ∑ m : Fin p, f (act m a) = 0) :
    ∑ a ∈ s, f a = 0 := by
  classical
  have himg : ∀ m : Fin p, s.image (act m) = s := by
    intro m
    exact Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr (fun a ha ↦ hmem m a ha))
      (Finset.card_image_of_injOn (hinj m)).ge
  have hstep : ∀ m : Fin p, ∑ a ∈ s, f (act m a) = ∑ a ∈ s, f a := by
    intro m
    conv_rhs => rw [← himg m]
    exact (Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq ↦ hinj m ha₁ ha₂ heq)).symm
  have hsum : (p : ℂ) * ∑ a ∈ s, f a = 0 := by
    calc (p : ℂ) * ∑ a ∈ s, f a
        = ∑ _m : Fin p, ∑ a ∈ s, f a := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∑ m : Fin p, ∑ a ∈ s, f (act m a) :=
          Finset.sum_congr rfl fun m _ ↦ (hstep m).symm
      _ = ∑ a ∈ s, ∑ m : Fin p, f (act m a) := Finset.sum_comm
      _ = ∑ _a ∈ s, (0 : ℂ) := Finset.sum_congr rfl horbit
      _ = 0 := Finset.sum_const_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  exact (mul_eq_zero.mp hsum).resolve_left hpC

private def singlePathZMod (p q m : ℕ) (γ : Fin m → ZMod q) (θ : ZMod q)
    (x : Fin m → ZMod q) : ZMod q :=
  pathQuadForm p q m (Equiv.refl (Fin m)) x + ∑ j : Fin m, γ j * x j + θ

private lemma singlePathZMod_update_sub_eq {p q m : ℕ} (γ : Fin m → ZMod q) (θ : ZMod q)
    (u v : Fin m → ZMod q) (jStar : Fin (m - 1))
    (hupper : ∀ j : Fin m, jStar.val + 1 < j.val → u j = v j) (δ : ZMod q) :
    let c : Fin m := ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩
    (singlePathZMod p q m γ θ (Function.update u c (u c + δ)) -
      singlePathZMod p q m γ θ (Function.update v c (v c + δ))) -
    (singlePathZMod p q m γ θ u - singlePathZMod p q m γ θ v) =
      ((q / p : ℕ) : ZMod q) * (u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩ -
        v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩) * δ := by
  intro c
  set u' := Function.update u c (u c + δ)
  set v' := Function.update v c (v c + δ)
  have hu'_ne : ∀ i : Fin m, i ≠ c → u' i = u i := fun i hi ↦ Function.update_of_ne hi _ u
  have hv'_ne : ∀ i : Fin m, i ≠ c → v' i = v i := fun i hi ↦ Function.update_of_ne hi _ v
  have hu'_c : u' c = u c + δ := Function.update_self c _ u
  have hv'_c : v' c = v c + δ := Function.update_self c _ v
  have hlin : (∑ j : Fin m, γ j * u' j - ∑ j : Fin m, γ j * v' j) -
      (∑ j : Fin m, γ j * u j - ∑ j : Fin m, γ j * v j) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjc : j = c
    · subst hjc
      rw [hu'_c, hv'_c]
      ring
    · rw [hu'_ne j hjc, hv'_ne j hjc]
      ring
  have hquad :
      (pathQuadForm p q m (Equiv.refl (Fin m)) u' -
        pathQuadForm p q m (Equiv.refl (Fin m)) v') -
      (pathQuadForm p q m (Equiv.refl (Fin m)) u -
        pathQuadForm p q m (Equiv.refl (Fin m)) v) =
      ((q / p : ℕ) : ZMod q) * (u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩ -
        v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩) * δ := by
    simp only [pathQuadForm_def, Equiv.refl_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin (m - 1),
        (u' ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * u' ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
          v' ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * v' ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
        (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
          v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) =
        if i = jStar then
          (u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩ -
            v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩) * δ
        else 0 := by
      intro i
      by_cases hij : i = jStar
      · subst hij
        have hne0 : (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin m) ≠ c := by
          intro h
          have hval := congrArg Fin.val h
          simp only [c] at hval
          omega
        have heq1 : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin m) = c := Fin.ext rfl
        rw [ite_eq_left rfl, hu'_ne _ hne0, hv'_ne _ hne0, heq1, hu'_c, hv'_c]
        ring
      · rw [ite_eq_right hij]
        have hne1 : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin m) ≠ c := by
          intro h
          apply hij
          ext
          exact Nat.succ_inj.mp (congrArg Fin.val h)
        by_cases heq0 : (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin m) = c
        · have hup : jStar.val + 1 < (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin m).val := by
            have hval := congrArg Fin.val heq0
            simp only [c] at hval
            simp only
            omega
          have huvNext := hupper ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ hup
          rw [heq0, hu'_c, hv'_c, hu'_ne _ hne1, hv'_ne _ hne1, huvNext]
          ring
        · rw [hu'_ne _ heq0, hv'_ne _ heq0, hu'_ne _ hne1, hv'_ne _ hne1]
          ring
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ jStar)]
    ring
  have htotal : (singlePathZMod p q m γ θ u' - singlePathZMod p q m γ θ v') -
      (singlePathZMod p q m γ θ u - singlePathZMod p q m γ θ v) =
      ((pathQuadForm p q m (Equiv.refl (Fin m)) u' -
        pathQuadForm p q m (Equiv.refl (Fin m)) v') -
      (pathQuadForm p q m (Equiv.refl (Fin m)) u -
        pathQuadForm p q m (Equiv.refl (Fin m)) v)) +
      ((∑ j : Fin m, γ j * u' j - ∑ j : Fin m, γ j * v' j) -
        (∑ j : Fin m, γ j * u j - ∑ j : Fin m, γ j * v j)) := by
    simp only [singlePathZMod]
    ring
  rw [htotal, hquad, hlin, add_zero]

private lemma pathQuadForm_comp_perm (p q n : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod q) :
    pathQuadForm p q n π x = pathQuadForm p q n (Equiv.refl (Fin n)) (x ∘ π) := by
  simp only [pathQuadForm_def, Equiv.refl_apply, Function.comp_apply]

end AlgebraicHelpers

/-! ### Single-Path Modular Shift Cancellation -/

section SinglePathCancellation

private def largestPathDiffFinset {p n : ℕ} (π : Equiv.Perm (Fin n))
    (u v : Fin n → Fin p) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j : Fin (n - 1) ↦
    u (π ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩) ≠ v (π ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩)

private lemma largestPathDiffFinset_nonempty {p n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    {u v : Fin n → Fin p} (huv : u ≠ v)
    (hend : u (π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      v (π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    (largestPathDiffFinset π u v).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  apply huv
  ext k
  have hk := (π.symm k).isLt
  by_cases hlast : (π.symm k).val = n - 1
  · have hkEq : k = π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
      have hfin : π.symm k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hlast
      rw [← hfin, Equiv.apply_symm_apply]
    rw [hkEq, hend]
  · have hlt : (π.symm k).val < n - 1 := by omega
    let j : Fin (n - 1) := ⟨(π.symm k).val, hlt⟩
    have hjNot : j ∉ largestPathDiffFinset π u v := by
      rw [hEmpty]
      exact Finset.notMem_empty j
    simp only [largestPathDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hjNot
    have hkEq : k = π ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ := by
      have hfin : (⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ : Fin n) = π.symm k := Fin.ext rfl
      rw [hfin, Equiv.apply_symm_apply]
    rw [hkEq, hjNot]

/-- Existence of the largest path index $j^* \in \{0, \dots, n - 2\}$ where two distinct digit
tuples with equal path-end coordinates differ. -/
theorem exists_largest_path_diff_lt {p n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    {u v : Fin n → Fin p} (huv : u ≠ v)
    (hend : u (π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      v (π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    ∃ jStar : Fin (n - 1),
      u (π ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩) ≠
        v (π ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩) ∧
      ∀ j : Fin n, jStar.val < j.val → u (π j) = v (π j) := by
  have hS := largestPathDiffFinset_nonempty hn π huv hend
  refine ⟨(largestPathDiffFinset π u v).max' hS, ?_, fun j hj ↦ ?_⟩
  · have hmem := Finset.max'_mem (largestPathDiffFinset π u v) hS
    simp only [largestPathDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · by_cases hjlast : j.val = n - 1
    · have hjEq : j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hjlast
      rw [hjEq, hend]
    · have hjlt : j.val < n - 1 := by omega
      let jFin : Fin (n - 1) := ⟨j.val, hjlt⟩
      have hjNot : jFin ∉ largestPathDiffFinset π u v := by
        intro hmem
        have hle := Finset.le_max' (largestPathDiffFinset π u v) jFin hmem
        exact Nat.not_lt_of_ge hle hj
      simp only [largestPathDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hjNot
      exact hjNot

/-- Single-path modular shift cancellation: for distinct $u, v \in \{0, \dots, p^n - 1\}$ with
$u_{\pi(n - 1)} = v_{\pi(n - 1)}$, shifting coordinate $c := \pi(j^* + 1)$ (where $j^* < n - 1$ is
the largest path index with $u_{\pi(j^*)} \neq v_{\pi(j^*)}$) preserves $u^{(m)} - v^{(m)} = u - v$
and satisfies $\sum_{m = 0}^{p - 1} \zeta_q^{H_{\pi, \gamma, \theta}(\mathbf{u}^{(m)}) -
H_{\pi, \gamma, \theta}(\mathbf{v}^{(m)})} = 0$. -/
theorem sum_pathMVF_shift_eq_zero {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) (γ : Fin n → ZMod q) (θ : ZMod q)
    {u v : Fin (p ^ n)} (huv : u ≠ v)
    (hend : bigEndianDigit p n (by omega) u (π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      bigEndianDigit p n (by omega) v (π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :
    ∃ jStar : Fin (n - 1),
      let c := π ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩
      (∀ m : Fin p,
        ((shiftDigitEquiv p n (by omega) c m u).val : ℤ) -
          ((shiftDigitEquiv p n (by omega) c m v).val : ℤ) = (u.val : ℤ) - (v.val : ℤ)) ∧
      ∑ m : Fin p,
        mvfChar p q n (by omega) (by omega) (pathMVF p q n π γ θ)
          (shiftDigitEquiv p n (by omega) c m u) *
        star (mvfChar p q n (by omega) (by omega) (pathMVF p q n π γ θ)
          (shiftDigitEquiv p n (by omega) c m v)) = 0 := by
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  have huvDigit : bigEndianDigit p n hpPos u ≠ bigEndianDigit p n hpPos v :=
    fun heq ↦ huv (eq_of_bigEndianDigit_eq hpPos (fun m ↦ congrFun heq m))
  obtain ⟨jStar, hjDiff, hjUpper⟩ := exists_largest_path_diff_lt hn π huvDigit hend
  let c := π ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩
  let j0 : Fin n := ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩
  let j1 : Fin n := ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩
  have hcEq : bigEndianDigit p n hpPos u c = bigEndianDigit p n hpPos v c :=
    hjUpper j1 (Nat.lt_succ_self jStar.val)
  refine ⟨jStar, fun m ↦ intCast_shiftDigitEquiv_sub_eq hpPos c m hcEq, ?_⟩
  set baseDiff : ZMod q :=
    pathMVF p q n π γ θ (bigEndianDigit p n hpPos u) -
      pathMVF p q n π γ θ (bigEndianDigit p n hpPos v)
  let kZ : ℤ :=
    ((bigEndianDigit p n hpPos u (π j0)).val : ℤ) -
      ((bigEndianDigit p n hpPos v (π j0)).val : ℤ)
  have hkNotDvd : ¬ ((p : ℤ) ∣ kZ) := by
    intro hd
    have h1lt : (bigEndianDigit p n hpPos u (π j0)).val < p :=
      (bigEndianDigit p n hpPos u (π j0)).isLt
    have h2lt : (bigEndianDigit p n hpPos v (π j0)).val < p :=
      (bigEndianDigit p n hpPos v (π j0)).isLt
    have hne : (bigEndianDigit p n hpPos u (π j0)).val ≠
        (bigEndianDigit p n hpPos v (π j0)).val :=
      fun heq ↦ hjDiff (Fin.ext heq)
    rcases hd with ⟨m, hm⟩
    have hm0 : m = 0 := by nlinarith
    subst hm0
    simp only [kZ] at hm
    omega
  have hterm : ∀ m : Fin p,
      mvfChar p q n hpPos hqPos (pathMVF p q n π γ θ)
          (shiftDigitEquiv p n hpPos c m u) *
        star (mvfChar p q n hpPos hqPos (pathMVF p q n π γ θ)
          (shiftDigitEquiv p n hpPos c m v)) =
      rootOfUnity q hqPos
        (pathMVF p q n π γ θ (bigEndianDigit p n hpPos (shiftDigitEquiv p n hpPos c m u)) -
          pathMVF p q n π γ θ (bigEndianDigit p n hpPos (shiftDigitEquiv p n hpPos c m v))) := by
    intro m
    rw [mvfChar_apply, mvfChar_apply, rootOfUnity_mul_star hqPos]
  rw [Finset.sum_congr rfl (fun m _ ↦ hterm m)]
  refine sum_rootOfUnity_sub_mul_div_eq_zero hp hq hpq baseDiff hkNotDvd fun m ↦ ?_
  let uZ : Fin n → ZMod q := fun j ↦ ((bigEndianDigit p n hpPos u (π j)).val : ZMod q)
  let vZ : Fin n → ZMod q := fun j ↦ ((bigEndianDigit p n hpPos v (π j)).val : ZMod q)
  let γZ : Fin n → ZMod q := fun j ↦ γ (π j)
  let d := bigEndianDigit p n hpPos u c
  let δ : ZMod q := (((finDigitShift p hpPos m d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q)
  have huShift : (fun j : Fin n ↦
      ((bigEndianDigit p n hpPos (shiftDigitEquiv p n hpPos c m u) (π j)).val : ZMod q)) =
      Function.update uZ j1 (uZ j1 + δ) := by
    ext j
    rw [bigEndianDigit_shiftDigitEquiv]
    by_cases hjj1 : j = j1
    · subst hjj1
      have hpi : π j1 = c := rfl
      rw [ite_eq_left hpi, Function.update_self]
      simp only [uZ, d, δ, hpi]
      ring
    · have hpi : π j ≠ c := fun heq ↦ hjj1 (π.injective heq)
      rw [ite_eq_right hpi, Function.update_of_ne hjj1]
  have hvShift : (fun j : Fin n ↦
      ((bigEndianDigit p n hpPos (shiftDigitEquiv p n hpPos c m v) (π j)).val : ZMod q)) =
      Function.update vZ j1 (vZ j1 + δ) := by
    ext j
    rw [bigEndianDigit_shiftDigitEquiv]
    by_cases hjj1 : j = j1
    · subst hjj1
      have hpi : π j1 = c := rfl
      rw [ite_eq_left hpi, Function.update_self]
      simp only [vZ, d, δ, hpi, hcEq]
      ring
    · have hpi : π j ≠ c := fun heq ↦ hjj1 (π.injective heq)
      rw [ite_eq_right hpi, Function.update_of_ne hjj1]
  have hreidx : ∀ x : Fin n → Fin p,
      pathMVF p q n π γ θ x =
        singlePathZMod p q n γZ θ (fun j ↦ ((x (π j)).val : ZMod q)) := by
    intro x
    rw [pathMVF_apply, singlePathZMod, pathQuadForm_comp_perm]
    congr 2
    exact (Fintype.sum_equiv π (fun j ↦ γZ j * ((x (π j)).val : ZMod q))
      (fun i ↦ γ i * ((x i).val : ZMod q)) (fun j ↦ by simp [γZ])).symm
  have halg := singlePathZMod_update_sub_eq (p := p) (q := q) γZ θ uZ vZ jStar
    (fun j hj ↦ by simp only [uZ, vZ, hjUpper j (Nat.lt_of_succ_lt hj)]) δ
  have hbase : baseDiff = singlePathZMod p q n γZ θ uZ - singlePathZMod p q n γZ θ vZ := by
    simp only [baseDiff, hreidx]
    rfl
  rw [hreidx, hreidx, huShift, hvShift]
  have hsubEq :
      singlePathZMod p q n γZ θ (Function.update uZ j1 (uZ j1 + δ)) -
        singlePathZMod p q n γZ θ (Function.update vZ j1 (vZ j1 + δ)) =
      baseDiff + ((q / p : ℕ) : ZMod q) * (uZ j0 - vZ j0) * δ := by
    rw [hbase, ← halg]
    ring
  rw [hsubEq]
  have hscaled : ((q / p : ℕ) : ZMod q) * (uZ j0 - vZ j0) * δ =
      -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
    have hmul := mul_div_zmod_sub_shiftDigit hpPos hpq d m
    calc ((q / p : ℕ) : ZMod q) * (uZ j0 - vZ j0) * δ
        = (uZ j0 - vZ j0) * (((q / p : ℕ) : ZMod q) * δ) := by ring
      _ = (uZ j0 - vZ j0) * (-(((q / p : ℕ) : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
        rw [hmul]
      _ = -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
        simp only [uZ, vZ, kZ]
        push_cast
        ring
  rw [hscaled, sub_eq_add_neg]

end SinglePathCancellation

/-! ### Disjoint-Path Type-II ZCCS, CCC Kernel, Uncorrelated Pairs, and Column PMEPR -/

section MultiPathConstruction

/-- Base $n$-variable multi-path MVF $f_\beta^\alpha(\mathbf{x})$ built from $k$ vertex-disjoint
Hamiltonian paths of lengths $n_0, \dots, n_{k-1} \ge 1$ packed along a bijection
$\pi \colon (\Sigma i : \mathrm{Fin}\,k, \mathrm{Fin}\,n_i) \simeq \mathrm{Fin}\,n$. -/
def multiPathBaseMVF (p q k : ℕ) (hp : 0 < p) (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (α β : Fin (p ^ k)) (x : Fin (∑ i : Fin k, sz i) → Fin p) : ZMod q :=
  ∑ i : Fin k,
    (pathMVF p q (sz i) (Equiv.refl (Fin (sz i)))
      (fun j ↦ γ (π ⟨i, j⟩)) (θ i) (fun j ↦ x (π ⟨i, j⟩)) +
    ((q / p : ℕ) : ZMod q) *
      (((bigEndianDigit p k hp α i).val : ZMod q) *
        ((x (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) +
      ((bigEndianDigit p k hp β i).val : ZMod q) *
        ((x (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)).val : ZMod q)))

/-- Definitional formula for `PaperLib.InformationTheory.multiPathBaseMVF`. -/
theorem multiPathBaseMVF_def (p q k : ℕ) (hp : 0 < p) (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (α β : Fin (p ^ k)) (x : Fin (∑ i : Fin k, sz i) → Fin p) :
    multiPathBaseMVF p q k hp sz hsz π γ θ α β x =
      ∑ i : Fin k,
        (pathMVF p q (sz i) (Equiv.refl (Fin (sz i)))
          (fun j ↦ γ (π ⟨i, j⟩)) (θ i) (fun j ↦ x (π ⟨i, j⟩)) +
        ((q / p : ℕ) : ZMod q) *
          (((bigEndianDigit p k hp α i).val : ZMod q) *
            ((x (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) +
          ((bigEndianDigit p k hp β i).val : ZMod q) *
            ((x (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)).val : ZMod q))) := by
  rw [multiPathBaseMVF]

/-- Full $(n + r)$-variable MVF $F_\beta^s(\mathbf{x}, \mathbf{y}) :=
(f_\beta^\alpha \oplus \Omega^\delta)(\mathbf{x}, \mathbf{y}) + g(\boldsymbol{\beta})$ for code
index $s = \alpha p^r + \delta \in \{0, \dots, p^{k+r} - 1\}$ and row index
$\beta \in \{0, \dots, p^k - 1\}$. -/
def multiPathMVF (p q k r : ℕ) (hp : 0 < p) (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) (s : Fin (p ^ (k + r))) (β : Fin (p ^ k)) :
    (Fin ((∑ i : Fin k, sz i) + r) → Fin p) → ZMod q :=
  let pAD := radixSplitEquiv p k r hp s
  fun xy ↦
    mvfDirectSum p q (∑ i : Fin k, sz i) r
      (multiPathBaseMVF p q k hp sz hsz π γ θ pAD.1 β)
      (walshMVF p q r hp pAD.2) xy +
    g (bigEndianDigit p k hp β)

/-- Definitional formula for `PaperLib.InformationTheory.multiPathMVF`. -/
theorem multiPathMVF_def (p q k r : ℕ) (hp : 0 < p) (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) (s : Fin (p ^ (k + r))) (β : Fin (p ^ k)) :
    multiPathMVF p q k r hp sz hsz π γ θ g s β =
      let pAD := radixSplitEquiv p k r hp s
      fun xy ↦
        mvfDirectSum p q (∑ i : Fin k, sz i) r
          (multiPathBaseMVF p q k hp sz hsz π γ θ pAD.1 β)
          (walshMVF p q r hp pAD.2) xy +
        g (bigEndianDigit p k hp β) := by
  rw [multiPathMVF]

/-- Evaluation of `PaperLib.InformationTheory.multiPathMVF`. -/
@[simp, grind =]
theorem multiPathMVF_apply (p q k r : ℕ) (hp : 0 < p) (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) (s : Fin (p ^ (k + r))) (β : Fin (p ^ k))
    (xy : Fin ((∑ i : Fin k, sz i) + r) → Fin p) :
    multiPathMVF p q k r hp sz hsz π γ θ g s β xy =
      mvfDirectSum p q (∑ i : Fin k, sz i) r
        (multiPathBaseMVF p q k hp sz hsz π γ θ
          (radixSplitEquiv p k r hp s).1 β)
        (walshMVF p q r hp (radixSplitEquiv p k r hp s).2) xy +
      g (bigEndianDigit p k hp β) := by
  rw [multiPathMVF]

/-- Matrix code family $\mathbf{C} = \{C_0, \dots, C_{p^{k+r} - 1}\}$ of $p^{k+r}$ matrices of
order $p^k \times p^{n+r}$ generated by `PaperLib.InformationTheory.multiPathMVF`. -/
noncomputable def multiPathCode (p q k r : ℕ) (hp : 0 < p) (hq : 0 < q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) :
    Fin (p ^ (k + r)) → Matrix (Fin (p ^ k)) (Fin (p ^ ((∑ i : Fin k, sz i) + r))) ℂ :=
  fun s ↦ Matrix.of fun β I ↦
    mvfChar p q ((∑ i : Fin k, sz i) + r) hp hq (multiPathMVF p q k r hp sz hsz π γ θ g s β) I

/-- Definitional formula for `PaperLib.InformationTheory.multiPathCode`. -/
theorem multiPathCode_def (p q k r : ℕ) (hp : 0 < p) (hq : 0 < q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) :
    multiPathCode p q k r hp hq sz hsz π γ θ g =
      fun s ↦ Matrix.of fun β I ↦
        mvfChar p q ((∑ i : Fin k, sz i) + r) hp hq
          (multiPathMVF p q k r hp sz hsz π γ θ g s β) I := by
  unfold multiPathCode
  rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.multiPathCode`. -/
@[simp, grind =]
theorem multiPathCode_apply (p q k r : ℕ) (hp : 0 < p) (hq : 0 < q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q)
    (s : Fin (p ^ (k + r))) (β : Fin (p ^ k)) (I : Fin (p ^ ((∑ i : Fin k, sz i) + r))) :
    multiPathCode p q k r hp hq sz hsz π γ θ g s β I =
      mvfChar p q ((∑ i : Fin k, sz i) + r) hp hq
        (multiPathMVF p q k r hp sz hsz π γ θ g s β) I := by
  simp only [multiPathCode_def, Matrix.of_apply]

/-- Unimodularity $\lvert (C_s)_{\beta, I} \rvert = 1$ of every entry of
`PaperLib.InformationTheory.multiPathCode`. -/
@[grind =]
theorem norm_multiPathCode (p q k r : ℕ) (hp : 0 < p) (hq : 0 < q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q)
    (s : Fin (p ^ (k + r))) (β : Fin (p ^ k)) (I : Fin (p ^ ((∑ i : Fin k, sz i) + r))) :
    ‖multiPathCode p q k r hp hq sz hsz π γ θ g s β I‖ = 1 :=
  norm_mvfChar p q ((∑ i : Fin k, sz i) + r) hp hq _ I

/-- Independence of all matrix aperiodic correlations $\mathcal{C}(C_s, C_t)(\tau)$ from the
row-dependent phase offset function $g(\boldsymbol{\beta})$. -/
theorem codeCrossCorr_multiPathCode_independent_of_offset (p q k r : ℕ) (hp : 0 < p) (hq : 0 < q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) (s t : Fin (p ^ (k + r))) (τ : ℤ) :
    codeCrossCorr (multiPathCode p q k r hp hq sz hsz π γ θ g s)
        (multiPathCode p q k r hp hq sz hsz π γ θ g t) τ =
      codeCrossCorr (multiPathCode p q k r hp hq sz hsz π γ θ 0 s)
        (multiPathCode p q k r hp hq sz hsz π γ θ 0 t) τ := by
  simp only [codeCrossCorr_apply, aperiodicCrossCorr_eq_sum_diffPairs, multiPathCode_apply,
    mvfChar_apply, rootOfUnity_mul_star hq, multiPathMVF_apply]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun jk _ ↦ ?_
  congr 1
  simp only [Pi.zero_apply]
  ring

/-- Zero-lag matrix correlation $\mathcal{C}(C_s, C_t)(0) = p^{n+r} p^k \cdot \delta_{s, t}$ for
`PaperLib.InformationTheory.multiPathCode`. -/
theorem codeCrossCorr_multiPathCode_zero_eq {p q k r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) (s t : Fin (p ^ (k + r))) :
    codeCrossCorr (multiPathCode p q k r (by omega) (by omega) sz hsz π γ θ g s)
        (multiPathCode p q k r (by omega) (by omega) sz hsz π γ θ g t) 0 =
      if s = t then
        ((p ^ ((∑ i : Fin k, sz i) + r) : ℕ) : ℂ) * ((p ^ k : ℕ) : ℂ)
      else 0 := by
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, ← codeAutoCorr_apply]
    exact codeAutoCorr_zero_of_norm_eq_one
      (norm_multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s)
  · rw [ite_eq_right hst, codeCrossCorr_multiPathCode_independent_of_offset]
    let n : ℕ := ∑ i : Fin k, sz i
    let αs := (radixSplitEquiv p k r hpPos s).1
    let δs := (radixSplitEquiv p k r hpPos s).2
    let αt := (radixSplitEquiv p k r hpPos t).1
    let δt := (radixSplitEquiv p k r hpPos t).2
    by_cases hδ : δs ≠ δt
    · rw [codeCrossCorr_apply]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [aperiodicCrossCorr_zero]
      have hsplit :
          (∑ I : Fin (p ^ (n + r)),
            multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β I *
              star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β I)) =
          (∑ I₁ : Fin (p ^ n),
            mvfChar p q n hpPos hqPos (multiPathBaseMVF p q k hpPos sz hsz π γ θ αs β) I₁ *
              star (mvfChar p q n hpPos hqPos
                (multiPathBaseMVF p q k hpPos sz hsz π γ θ αt β) I₁)) *
          (∑ I₂ : Fin (p ^ r),
            mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δs) I₂ *
              star (mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δt) I₂)) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type (f := fun pI : Fin (p ^ n) × Fin (p ^ r) ↦
          mvfChar p q n hpPos hqPos (multiPathBaseMVF p q k hpPos sz hsz π γ θ αs β) pI.1 *
            star (mvfChar p q n hpPos hqPos
              (multiPathBaseMVF p q k hpPos sz hsz π γ θ αt β) pI.1) *
          (mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δs) pI.2 *
            star (mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δt) pI.2)))]
        symm
        exact Fintype.sum_equiv (radixSplitEquiv p n r hpPos).symm
          (fun pI : Fin (p ^ n) × Fin (p ^ r) ↦
            mvfChar p q n hpPos hqPos (multiPathBaseMVF p q k hpPos sz hsz π γ θ αs β) pI.1 *
              star (mvfChar p q n hpPos hqPos
                (multiPathBaseMVF p q k hpPos sz hsz π γ θ αt β) pI.1) *
            (mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δs) pI.2 *
              star (mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δt) pI.2)))
          (fun I : Fin (p ^ (n + r)) ↦
            multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β I *
              star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β I))
          (fun pI ↦ by
            simp only [multiPathCode_apply, multiPathMVF_def, Pi.zero_apply, add_zero]
            have h1 := mvfChar_mvfDirectSum p q (∑ i : Fin k, sz i) r hpPos hqPos
              (multiPathBaseMVF p q k hpPos sz hsz π γ θ αs β) (walshMVF p q r hpPos δs) pI.1 pI.2
            have h2 := mvfChar_mvfDirectSum p q (∑ i : Fin k, sz i) r hpPos hqPos
              (multiPathBaseMVF p q k hpPos sz hsz π γ θ αt β) (walshMVF p q r hpPos δt) pI.1 pI.2
            dsimp only [n] at h1 h2 ⊢
            rw [h1, h2, star_mul]
            ring)
      have hwalsh :
          (∑ I₂ : Fin (p ^ r),
            mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δs) I₂ *
              star (mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δt) I₂)) = 0 := by
        simpa [aperiodicCrossCorr_zero] using
          aperiodicCrossCorr_mvfChar_walshMVF_zero hp hq hpq hδ
      rw [hsplit, hwalsh, mul_zero]
    · push Not at hδ
      have hα : αs ≠ αt := by
        intro hαEq
        exact hst ((radixSplitEquiv p k r hpPos).injective (Prod.ext hαEq hδ))
      have hex : ∃ i₀ : Fin k, bigEndianDigit p k hpPos αs i₀ ≠ bigEndianDigit p k hpPos αt i₀ := by
        by_contra hAll
        push Not at hAll
        exact hα (eq_of_bigEndianDigit_eq hpPos (fun i ↦ hAll i))
      rcases hex with ⟨i₀, hi₀⟩
      let v₀ : Fin (n + r) := Fin.castAdd r (π ⟨i₀, ⟨0, hsz i₀⟩⟩)
      rw [codeCrossCorr_apply]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [aperiodicCrossCorr_zero]
      refine sum_eq_zero_of_fin_orbit hpPos Finset.univ
        (fun I ↦ multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β I *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β I))
        (fun m I ↦ shiftDigitEquiv p (n + r) hpPos v₀ m I)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun m _ _ _ _ hEq ↦ (shiftDigitEquiv p (n + r) hpPos v₀ m).injective hEq)
        (fun I _ ↦ ?_)
      have hterm : ∀ m : Fin p,
          multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β
              (shiftDigitEquiv p (n + r) hpPos v₀ m I) *
            star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β
              (shiftDigitEquiv p (n + r) hpPos v₀ m I)) =
          rootOfUnity q hqPos
            (multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β
              (bigEndianDigit p (n + r) hpPos (shiftDigitEquiv p (n + r) hpPos v₀ m I)) -
            multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β
              (bigEndianDigit p (n + r) hpPos (shiftDigitEquiv p (n + r) hpPos v₀ m I))) := by
        intro m
        rw [multiPathCode_apply, multiPathCode_apply, mvfChar_apply, mvfChar_apply,
          rootOfUnity_mul_star hqPos]
      rw [Finset.sum_congr rfl (fun m _ ↦ hterm m)]
      set baseDiff : ZMod q :=
        multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β (bigEndianDigit p (n + r) hpPos I) -
          multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β (bigEndianDigit p (n + r) hpPos I)
      let kZ : ℤ :=
        ((bigEndianDigit p k hpPos αs i₀).val : ℤ) -
          ((bigEndianDigit p k hpPos αt i₀).val : ℤ)
      have hkNotDvd : ¬ ((p : ℤ) ∣ kZ) := by
        intro hd
        have h1lt : (bigEndianDigit p k hpPos αs i₀).val < p :=
          (bigEndianDigit p k hpPos αs i₀).isLt
        have h2lt : (bigEndianDigit p k hpPos αt i₀).val < p :=
          (bigEndianDigit p k hpPos αt i₀).isLt
        have hne : (bigEndianDigit p k hpPos αs i₀).val ≠
            (bigEndianDigit p k hpPos αt i₀).val :=
          fun heq ↦ hi₀ (Fin.ext heq)
        rcases hd with ⟨m, hm⟩
        have hm0 : m = 0 := by nlinarith
        subst hm0
        simp only [kZ] at hm
        omega
      have hδEq : (radixSplitEquiv p k r hpPos s).2 = (radixSplitEquiv p k r hpPos t).2 := hδ
      have hdiffAt : ∀ J : Fin (p ^ (n + r)),
          multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β (bigEndianDigit p (n + r) hpPos J) -
            multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β (bigEndianDigit p (n + r) hpPos J) =
          ((q / p : ℕ) : ZMod q) * ∑ i : Fin k,
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i).val : ZMod q)) *
              ((bigEndianDigit p (n + r) hpPos J
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) := by
        intro J
        simp only [multiPathMVF_apply, mvfDirectSum_apply, multiPathBaseMVF_def,
          Pi.zero_apply, add_zero, hδEq]
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hdiff0 : baseDiff =
          ((q / p : ℕ) : ZMod q) * ∑ i : Fin k,
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i).val : ZMod q)) *
              ((bigEndianDigit p (n + r) hpPos I
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) := hdiffAt I
      refine sum_rootOfUnity_sub_mul_div_eq_zero hp hq hpq baseDiff hkNotDvd fun m ↦ ?_
      let d := bigEndianDigit p (n + r) hpPos I v₀
      let δ : ZMod q := (((finDigitShift p hpPos m d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q)
      rw [hdiffAt (shiftDigitEquiv p (n + r) hpPos v₀ m I)]
      have hsumStep :
          (∑ i : Fin k,
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i).val : ZMod q)) *
              ((bigEndianDigit p (n + r) hpPos (shiftDigitEquiv p (n + r) hpPos v₀ m I)
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q)) -
          (∑ i : Fin k,
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i).val : ZMod q)) *
              ((bigEndianDigit p (n + r) hpPos I
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q)) =
          (((bigEndianDigit p k hpPos αs i₀).val : ZMod q) -
            ((bigEndianDigit p k hpPos αt i₀).val : ZMod q)) * δ := by
        rw [← Finset.sum_sub_distrib]
        have htermI : ∀ i : Fin k,
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i).val : ZMod q)) *
              ((bigEndianDigit p (n + r) hpPos (shiftDigitEquiv p (n + r) hpPos v₀ m I)
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) -
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i).val : ZMod q)) *
              ((bigEndianDigit p (n + r) hpPos I
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) =
            if i = i₀ then
              (((bigEndianDigit p k hpPos αs i₀).val : ZMod q) -
                ((bigEndianDigit p k hpPos αt i₀).val : ZMod q)) * δ
            else 0 := by
          intro i
          rw [bigEndianDigit_shiftDigitEquiv]
          by_cases hii₀ : i = i₀
          · subst hii₀
            have hvEq : Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩) = v₀ := rfl
            rw [ite_eq_left hvEq, ite_eq_left rfl]
            simp only [d, δ, hvEq]
            ring
          · have hvNe : Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩) ≠ v₀ := by
              intro hEq
              have hpi : π ⟨i, ⟨0, hsz i⟩⟩ = π ⟨i₀, ⟨0, hsz i₀⟩⟩ := Fin.castAdd_inj.mp hEq
              have hsig : (⟨i, ⟨0, hsz i⟩⟩ : Σ a : Fin k, Fin (sz a)) = ⟨i₀, ⟨0, hsz i₀⟩⟩ :=
                π.injective hpi
              exact hii₀ (congrArg Sigma.fst hsig)
            rw [ite_eq_right hvNe, ite_eq_right hii₀, sub_self]
        rw [Finset.sum_congr rfl (fun i _ ↦ htermI i), Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ i₀)]
      have hsub2 :
          ((q / p : ℕ) : ZMod q) * ∑ i : Fin k,
            (((bigEndianDigit p k hpPos αs i).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i).val : ZMod q)) *
              ((bigEndianDigit p (n + r) hpPos (shiftDigitEquiv p (n + r) hpPos v₀ m I)
                (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) =
          baseDiff + ((q / p : ℕ) : ZMod q) *
            ((((bigEndianDigit p k hpPos αs i₀).val : ZMod q) -
              ((bigEndianDigit p k hpPos αt i₀).val : ZMod q)) * δ) := by
        rw [hdiff0, ← mul_add, ← hsumStep]
        ring
      rw [hsub2]
      have hmul := mul_div_zmod_sub_shiftDigit hpPos hpq d m
      have hscaled : ((q / p : ℕ) : ZMod q) *
          ((((bigEndianDigit p k hpPos αs i₀).val : ZMod q) -
            ((bigEndianDigit p k hpPos αt i₀).val : ZMod q)) * δ) =
          -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
        calc ((q / p : ℕ) : ZMod q) *
              ((((bigEndianDigit p k hpPos αs i₀).val : ZMod q) -
                ((bigEndianDigit p k hpPos αt i₀).val : ZMod q)) * δ)
            = (((bigEndianDigit p k hpPos αs i₀).val : ZMod q) -
                ((bigEndianDigit p k hpPos αt i₀).val : ZMod q)) *
                (((q / p : ℕ) : ZMod q) * δ) := by ring
          _ = (((bigEndianDigit p k hpPos αs i₀).val : ZMod q) -
                ((bigEndianDigit p k hpPos αt i₀).val : ZMod q)) *
                (-(((q / p : ℕ) : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
            rw [hmul]
          _ = -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
            simp only [kZ]
            push_cast
            ring
      rw [hscaled, sub_eq_add_neg]

end MultiPathConstruction

end PaperLib.InformationTheory
