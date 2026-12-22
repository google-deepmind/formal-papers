module

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Chain
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Invariant Factors and `GL_n(ℤ)`-Orbits of Sublattices of `ℤ^n`

This module develops the Smith normal form divisibility chain and `GL_n(ℤ)`-orbit classification
for `ℤ`-submodules of `Fin n → ℤ`.

## Main results
* `Submodule.snfChain`, `Submodule.snfChain_eq_iff_exists_glInt_map_eq` — canonical SNF chain
  `1 ≤ d₁ ∣ ⋯ ∣ dᵣ` (`r ≤ n`) classifying `GL_n(ℤ)`-orbits of submodules of `Fin n → ℤ`.
* `Submodule.snfChain_eq_of_forall_quotient_smul_addEquiv` — determination of `snfChain` from the
  finite quotients `(Fin n → ℤ) ⧸ (M ⊔ (m : ℤ) • ⊤)` for all `m > 0`.
* `Submodule.invariantFactors_quotient_of_snfChain`, `Submodule.index_eq_prod_snfChain`,
  `Submodule.finiteIndex_glInt_invariant_iff_eq_smul_top` — invariant factors, index, and
  `GL_n(ℤ)`-invariant finite-index sublattices `(m : ℤ) • ⊤`.
* `Submodule.card_index_prime_eq_geomSum`, `Submodule.card_index_prime_eq_div`,
  `Submodule.finite_finiteIndex_of_index_eq`,
  `Submodule.glIntOrbitQuotientEquivInvariantFactorChain` — prime-index count, finiteness, and
  `GL_n(ℤ)`-orbit classification at fixed positive index `m`.

All results are proved under standard Lean axioms.

## References

* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).
-/

open scoped Pointwise

namespace Submodule

/-! ### Private helpers: `GL_n(ℤ)`, diagonal lattices, and quotients -/

private def basisVec {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single (M := fun _ : Fin n ↦ ℤ) i 1

@[simp]
private lemma basisVec_apply {n : ℕ} (i j : Fin n) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private noncomputable def glOfLinearEquiv {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    Matrix.GeneralLinearGroup (Fin n) ℤ :=
  Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)

private lemma glOfLinearEquiv_mulVecLin {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    ((glOfLinearEquiv e : Matrix (Fin n) (Fin n) ℤ).mulVecLin) = e.toLinearMap := by
  have h := Matrix.GeneralLinearGroup.coe_toLin (A := glOfLinearEquiv e)
  rw [glOfLinearEquiv, MulEquiv.apply_symm_apply] at h; exact h.symm

private def linearEquivOfGL {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv

private lemma linearEquivOfGL_toLinearMap {n : ℕ} (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (linearEquivOfGL γ).toLinearMap = (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin :=
  Matrix.GeneralLinearGroup.coe_toLin (A := γ)

private def diagSpan {n : ℕ} (d : List ℕ) (hd : d.length ≤ n) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range fun i : Fin d.length ↦ (d[i] : ℤ) • basisVec (Fin.castLE hd i))

private def diagSpanFn {n r : ℕ} (hr : r ≤ n) (d : Fin r → ℕ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range fun i : Fin r ↦ (d i : ℤ) • basisVec (Fin.castLE hr i))

private lemma diagSpan_ofFn {n r : ℕ} (hr : r ≤ n) (d : Fin r → ℕ) :
    diagSpan (List.ofFn d) (by simpa using hr) = diagSpanFn hr d := by
  unfold diagSpan diagSpanFn; congr 1; ext x; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by simpa using i.isLt⟩, by simpa [Fin.castLE] using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by simp⟩, by simpa [Fin.castLE] using hi⟩⟩

private lemma mem_diagSpan_iff {n : ℕ} {d : List ℕ} (hd : d.length ≤ n) (v : Fin n → ℤ) :
    v ∈ diagSpan d hd ↔
      (∀ i : Fin d.length, (d[i] : ℤ) ∣ v (Fin.castLE hd i)) ∧
      (∀ j : Fin n, d.length ≤ (j : ℕ) → v j = 0) := by
  constructor
  · intro hv; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, basisVec_apply]
        by_cases hki : k = i
        · subst hki; simp
        · simp [show Fin.castLE hd k ≠ Fin.castLE hd i from
            fun h ↦ hki (Fin.ext (by simpa using congrArg Fin.val h))]
      · simp [show j ≠ Fin.castLE hd i from fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castLE] at this; omega]
    · rintro x y _ _ ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩
      exact ⟨fun i ↦ dvd_add (hx₁ i) (hy₁ i), fun j hj ↦ by simp [hx₂ j hj, hy₂ j hj]⟩
    · rintro a x _ ⟨hx₁, hx₂⟩
      exact ⟨fun i ↦ dvd_mul_of_dvd_right (hx₁ i) a, fun j hj ↦ by simp [hx₂ j hj]⟩
  · rintro ⟨hdvd, hzero⟩; choose c hc using hdvd
    have hv : v = ∑ i : Fin d.length, c i • ((d[i] : ℤ) • basisVec (Fin.castLE hd i)) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply]
      by_cases hj : (j : ℕ) < d.length
      · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi ↦ by
            simp [show j ≠ Fin.castLE hd i from
              fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h.symm))])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        change v j = c ⟨j, hj⟩ * (d[(j : ℕ)] * if j = Fin.castLE hd ⟨j, hj⟩ then 1 else 0)
        rw [show (if j = Fin.castLE hd ⟨j, hj⟩ then (1 : ℤ) else 0) = 1 from
          ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext rfl) h, mul_one, mul_comm]
        exact hc ⟨j, hj⟩
      · rw [hzero j (by omega)]; exact (Finset.sum_eq_zero fun i _ ↦ by
          simp [show j ≠ Fin.castLE hd i from fun h ↦ by
            have := congrArg Fin.val h; simp only [Fin.val_castLE] at this; omega]).symm
    exact hv ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma mem_zsmul_top_iff {n : ℕ} (m : ℕ) (v : Fin n → ℤ) :
    v ∈ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) ↔ ∀ j : Fin n, (m : ℤ) ∣ v j := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨w, _, hw⟩ j ↦ ⟨w j, by simpa using (congrFun hw j).symm⟩,
    fun h ↦ let ⟨w, hw⟩ := Classical.axiomOfChoice h; ⟨w, trivial, funext fun j ↦ (hw j).symm⟩⟩

private lemma map_zsmul_top {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (m : ℕ) :
    ((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).map e.toLinearMap =
      (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
  ext y; rw [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    rcases hx with ⟨w, _, rfl⟩; exact ⟨e w, trivial, by rw [map_smul]; rfl⟩
  · rintro ⟨w, _, rfl⟩
    exact ⟨(m : ℤ) • e.symm w,
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨e.symm w, trivial, rfl⟩,
      by rw [map_smul, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]⟩

private lemma mem_diagSpan_sup_smul_top_iff {n : ℕ} {d : List ℕ} (hd : d.length ≤ n)
    (m : ℕ) (v : Fin n → ℤ) :
    v ∈ diagSpan d hd ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) ↔
      ∀ j : Fin n,
        (if hj : (j : ℕ) < d.length then (Nat.gcd m d[j] : ℤ) else (m : ℤ)) ∣ v j := by
  rw [Submodule.mem_sup]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ j; rw [mem_diagSpan_iff] at hx; rw [mem_zsmul_top_iff] at hy
    by_cases hj : (j : ℕ) < d.length
    · simp only [hj, ↓reduceDIte, Pi.add_apply]
      exact dvd_add (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right m d[j])) (hx.1 ⟨j, hj⟩))
        (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left m d[j])) (hy j))
    · simp only [hj, ↓reduceDIte, Pi.add_apply]; rw [hx.2 j (by omega), zero_add]; exact hy j
  · intro hv
    have hv_sum : v = ∑ j : Fin n, v j • basisVec j := by ext k; simp [Finset.sum_apply]
    suffices hterm : ∀ j : Fin n,
        v j • basisVec j ∈ diagSpan d hd ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) from
      Submodule.mem_sup.mp (hv_sum ▸ Submodule.sum_mem _ fun j _ ↦ hterm j)
    intro j; by_cases hj : (j : ℕ) < d.length
    · have hdv := hv j; simp only [hj, ↓reduceDIte] at hdv; rcases hdv with ⟨t, ht⟩
      have hbez : (Nat.gcd m d[j] : ℤ) =
          (m : ℤ) * Int.gcdA (m : ℤ) (d[j] : ℤ) + (d[j] : ℤ) * Int.gcdB (m : ℤ) (d[j] : ℤ) := by
        have h := Int.gcd_eq_gcd_ab (m : ℤ) (d[j] : ℤ); rwa [Int.gcd_natCast_natCast] at h
      have hsplit : v j • basisVec j =
          (Int.gcdB (m : ℤ) (d[j] : ℤ) * t) • ((d[j] : ℤ) • basisVec (Fin.castLE hd ⟨j, hj⟩)) +
          (m : ℤ) • ((Int.gcdA (m : ℤ) (d[j] : ℤ) * t) • basisVec j) := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply,
          show Fin.castLE hd ⟨j, hj⟩ = j from Fin.ext rfl]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, mul_one, ht, hbez]; ring
        · simp [hkj]
      exact hsplit ▸ Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩))
        ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, trivial, rfl⟩)
    · have hdv := hv j; simp only [hj, ↓reduceDIte] at hdv; rcases hdv with ⟨t, ht⟩
      refine Submodule.mem_sup_right ((mem_zsmul_top_iff m _).mpr fun k ↦ ?_)
      by_cases hkj : k = j
      · subst hkj; simp [ht]
      · simp [hkj]

private lemma nonempty_quotient_diagSpan_addEquiv {n : ℕ} (d : List ℕ) (hd : d.length ≤ n) :
    Nonempty (((Fin n → ℤ) ⧸ (diagSpan d hd).toAddSubgroup) ≃+
      (∀ i : Fin d.length, ZMod d[i]) × (Fin (n - d.length) → ℤ)) := by
  let φ : (Fin n → ℤ) →+ (∀ i : Fin d.length, ZMod d[i]) × (Fin (n - d.length) → ℤ) :=
    { toFun := fun v ↦
        (fun i ↦ (v (Fin.castLE hd i) : ZMod d[i]), fun k ↦ v ⟨d.length + k, by omega⟩)
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩; choose z hz using fun i : Fin d.length ↦ ZMod.intCast_surjective (a i)
    refine ⟨fun j ↦ if hj : (j : ℕ) < d.length then z ⟨j, hj⟩ else b ⟨j - d.length, by omega⟩, ?_⟩
    ext i
    · simpa [φ, Fin.val_castLE, i.isLt] using hz i
    · simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        show ¬ (d.length + (i : ℕ) < d.length) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  have hker : φ.ker = (diagSpan d hd).toAddSubgroup := by
    ext v; rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, mem_diagSpan_iff]
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ h2 ⟨d.length + k, by omega⟩ (by simp)⟩⟩
    convert h2 ⟨(j : ℕ) - d.length, by omega⟩ using 2; ext; dsimp; omega
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

private lemma nonempty_quotient_diagSpan_sup_smul_addEquiv {n : ℕ} (d : List ℕ)
    (hd : d.length ≤ n) (m : ℕ) :
    Nonempty (((Fin n → ℤ) ⧸ (diagSpan d hd ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n →
      ℤ))).toAddSubgroup) ≃+
      (∀ j : Fin n, ZMod (if hj : (j : ℕ) < d.length then Nat.gcd m d[j] else m))) := by
  let k : Fin n → ℕ := fun j ↦ if hj : (j : ℕ) < d.length then Nat.gcd m d[j] else m
  let φ : (Fin n → ℤ) →+ (∀ j : Fin n, ZMod (k j)) :=
    { toFun := fun v j ↦ (v j : ZMod (k j)), map_zero' := by ext j; simp
      map_add' := fun _ _ ↦ by ext j; simp }
  have hsurj : Function.Surjective φ := fun a ↦
    ⟨fun j ↦ (ZMod.intCast_surjective (a j)).choose,
      funext fun j ↦ (ZMod.intCast_surjective (a j)).choose_spec⟩
  have hker : φ.ker = (diagSpan d hd ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup := by
    ext v; rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, mem_diagSpan_sup_smul_top_iff]
    simp only [φ, k, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor <;> intro h j <;> specialize h j <;> split_ifs at h ⊢ <;> exact h
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

/-! ### Unimodular `2 × 2` gcd/lcm move and divisibility-sorted SNF existence -/

private def bezoutLinearEquiv {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a' b' : ℕ) (u v : ℤ) (huv : (a' : ℤ) * u + (b' : ℤ) * v = 1) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun x k :=
    if k = i then x i + x j
    else if k = j then -(v * (b' : ℤ)) * x i + (u * (a' : ℤ)) * x j
    else x k
  invFun y k :=
    if k = i then (u * (a' : ℤ)) * y i - y j
    else if k = j then (v * (b' : ℤ)) * y i + y j
    else y k
  map_add' x y := by ext k; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv x := by
    ext k; by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm]
      calc u * (a' : ℤ) * (x k + x j) - (-(v * (b' : ℤ)) * x k + u * (a' : ℤ) * x j)
          = ((a' : ℤ) * u + (b' : ℤ) * v) * x k := by ring
        _ = x k := by rw [huv, one_mul]
    · by_cases hkj : k = j
      · subst hkj; simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hki, ↓reduceIte]
        calc v * (b' : ℤ) * (x i + x k) + (-(v * (b' : ℤ)) * x i + u * (a' : ℤ) * x k)
            = ((a' : ℤ) * u + (b' : ℤ) * v) * x k := by ring
          _ = x k := by rw [huv, one_mul]
      · simp [hki, hkj]
  right_inv y := by
    ext k; by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm]
      calc (u * (a' : ℤ) * y k - y j) + (v * (b' : ℤ) * y k + y j)
          = ((a' : ℤ) * u + (b' : ℤ) * v) * y k := by ring
        _ = y k := by rw [huv, one_mul]
    · by_cases hkj : k = j
      · subst hkj; simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hki, ↓reduceIte]
        calc -(v * (b' : ℤ)) * (u * (a' : ℤ) * y i - y k) +
              u * (a' : ℤ) * (v * (b' : ℤ) * y i + y k)
            = ((a' : ℤ) * u + (b' : ℤ) * v) * y k := by ring
          _ = y k := by rw [huv, one_mul]
      · simp [hki, hkj]

private lemma exists_bezoutLinearEquiv_map_diagSpanFn {n r : ℕ} (hr : r ≤ n) (d : Fin r → ℕ)
    (hd : ∀ k, 0 < d k) {i j : Fin r} (hij : i ≠ j) :
    ∃ e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
      (diagSpanFn hr d).map e.toLinearMap =
        diagSpanFn hr (Function.update (Function.update d j (Nat.lcm (d i) (d j))) i
          (Nat.gcd (d i) (d j))) := by
  set d' := Function.update (Function.update d j (Nat.lcm (d i) (d j))) i (Nat.gcd (d i) (d j))
  set i' : Fin n := Fin.castLE hr i; set j' : Fin n := Fin.castLE hr j
  set g : ℕ := Nat.gcd (d i) (d j); set a' : ℕ := d i / g; set b' : ℕ := d j / g
  set u : ℤ := Int.gcdA (a' : ℤ) (b' : ℤ); set v : ℤ := Int.gcdB (a' : ℤ) (b' : ℤ)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (d j) (hd i)
  have huv : (a' : ℤ) * u + (b' : ℤ) * v = 1 := by
    have h := Int.gcd_eq_gcd_ab (a' : ℤ) (b' : ℤ)
    rw [Int.gcd_natCast_natCast, (Nat.coprime_div_gcd_div_gcd hg).gcd_eq_one] at h; exact h.symm
  have hne : ∀ {x y : Fin r}, x ≠ y → Fin.castLE hr x ≠ Fin.castLE hr y :=
    fun hxy h ↦ hxy (Fin.ext (by simpa using congrArg Fin.val h))
  have hij' : i' ≠ j' := hne hij
  let e := bezoutLinearEquiv i' j' hij' a' b' u v huv
  have hga : g * a' = d i := Nat.mul_div_cancel' (Nat.gcd_dvd_left (d i) (d j))
  have hgb : g * b' = d j := Nat.mul_div_cancel' (Nat.gcd_dvd_right (d i) (d j))
  have hlcm : Nat.lcm (d i) (d j) = g * a' * b' := by
    nlinarith [Nat.gcd_mul_lcm (d i) (d j), hga, hgb]
  have hgen : ∀ (f : Fin r → ℕ) (k : Fin r), (f k : ℤ) • basisVec (Fin.castLE hr k) ∈
      diagSpanFn hr f := fun f k ↦ Submodule.subset_span ⟨k, rfl⟩
  have hmem_g : (g : ℤ) • basisVec i' ∈ diagSpanFn hr d' := by simpa [d', g, i'] using hgen d' i
  have hmem_l : (Nat.lcm (d i) (d j) : ℤ) • basisVec j' ∈ diagSpanFn hr d' := by
    simpa [d', hij.symm, j'] using hgen d' j
  have hga' : (d i : ℤ) = (a' : ℤ) * (g : ℤ) := by exact_mod_cast hga.symm.trans (mul_comm _ _)
  have hgb' : (d j : ℤ) = (b' : ℤ) * (g : ℤ) := by exact_mod_cast hgb.symm.trans (mul_comm _ _)
  have hlcm1 : (Nat.lcm (d i) (d j) : ℤ) = (b' : ℤ) * (d i : ℤ) := by
    exact_mod_cast (by rw [hlcm, hga, mul_comm] : Nat.lcm (d i) (d j) = b' * d i)
  have hlcm2 : (Nat.lcm (d i) (d j) : ℤ) = (a' : ℤ) * (d j : ℤ) := by
    exact_mod_cast (by rw [hlcm, ← hgb]; ring : Nat.lcm (d i) (d j) = a' * d j)
  have hle₁ : (diagSpanFn hr d).map e.toLinearMap ≤ diagSpanFn hr d' := by
    rw [diagSpanFn, Submodule.map_span_le]; rintro _ ⟨k, rfl⟩; dsimp only; rw
        [LinearEquiv.coe_toLinearMap]
    by_cases hki : k = i
    · subst hki; have hvec : e ((d k : ℤ) • basisVec i') =
          (a' : ℤ) • ((g : ℤ) • basisVec i') +
            (-v) • ((Nat.lcm (d k) (d j) : ℤ) • basisVec j') := by
        ext l; simp only [e, bezoutLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul, basisVec_apply]
        by_cases hli : l = i' <;> by_cases hlj : l = j' <;>
          simp [hli, hlj, hij', hij'.symm, hga', hlcm1]; ring
      rw [show Fin.castLE hr k = i' from rfl, hvec]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem_g) (Submodule.smul_mem _ _ hmem_l)
    · by_cases hkj : k = j
      · subst hkj; have hvec : e ((d k : ℤ) • basisVec j') =
            (b' : ℤ) • ((g : ℤ) • basisVec i') + u • ((Nat.lcm (d i) (d k) : ℤ) • basisVec j') := by
          ext l; simp only [e, bezoutLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul, basisVec_apply]
          by_cases hli : l = i' <;> by_cases hlj : l = j' <;>
            simp [hli, hlj, hij', hij'.symm, hgb', hlcm2]; ring
        rw [show Fin.castLE hr k = j' from rfl, hvec]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem_g) (Submodule.smul_mem _ _ hmem_l)
      · rw [map_smul, show e (basisVec (Fin.castLE hr k)) = basisVec (Fin.castLE hr k) from by
            ext l; simp only [e, bezoutLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, basisVec_apply]
            have hki' : i' ≠ Fin.castLE hr k := (hne hki).symm
            have hkj' : j' ≠ Fin.castLE hr k := (hne hkj).symm
            split_ifs <;> simp_all]
        simpa [d', hki, hkj] using hgen d' k
  have hle₂ : (diagSpanFn hr d').map e.symm.toLinearMap ≤ diagSpanFn hr d := by
    rw [diagSpanFn, Submodule.map_span_le]; rintro _ ⟨k, rfl⟩; dsimp only; rw
        [LinearEquiv.coe_toLinearMap]
    by_cases hki : k = i
    · subst hki; have hvec : e.symm ((d' k : ℤ) • basisVec i') =
          u • ((d k : ℤ) • basisVec i') + v • ((d j : ℤ) • basisVec j') := by
        ext l; simp only [e, bezoutLinearEquiv, LinearEquiv.coe_symm_mk, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, basisVec_apply, d', Function.update_self]
        by_cases hli : l = i'
        · subst hli; simp [hij', hij'.symm, hga', g]; ring
        · by_cases hlj : l = j'
          · subst hlj; simp [hij'.symm, hgb', g]; ring
          · simp [hli, hlj]
      rw [show Fin.castLE hr k = i' from rfl, hvec]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hgen d k))
        (Submodule.smul_mem _ _ (hgen d j))
    · by_cases hkj : k = j
      · subst hkj; have hvec : e.symm ((d' k : ℤ) • basisVec j') =
            (-(b' : ℤ)) • ((d i : ℤ) • basisVec i') + (a' : ℤ) • ((d k : ℤ) • basisVec j') := by
          ext l; simp only [e, bezoutLinearEquiv, LinearEquiv.coe_symm_mk, Pi.smul_apply,
            Pi.add_apply, smul_eq_mul, basisVec_apply, d', Function.update_of_ne hki,
            Function.update_self]
          by_cases hli : l = i'
          · subst hli; simp [hij', hlcm1]
          · by_cases hlj : l = j'
            · subst hlj; simp [hij', hij'.symm, hlcm2]
            · simp [hli, hlj]
        rw [show Fin.castLE hr k = j' from rfl, hvec]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hgen d i))
          (Submodule.smul_mem _ _ (hgen d k))
      · rw [show d' k = d k by simp [d', hki, hkj], map_smul,
          show e.symm (basisVec (Fin.castLE hr k)) = basisVec (Fin.castLE hr k) from by
            ext l; simp only [e, bezoutLinearEquiv, LinearEquiv.coe_symm_mk, basisVec_apply]
            have hki' : i' ≠ Fin.castLE hr k := (hne hki).symm
            have hkj' : j' ≠ Fin.castLE hr k := (hne hkj).symm
            split_ifs <;> simp_all]
        exact hgen d k
  refine ⟨e, le_antisymm hle₁ ?_⟩
  have hmap := Submodule.map_mono (f := e.toLinearMap) hle₂
  rwa [← Submodule.map_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by
    ext x; simp, Submodule.map_id] at hmap

private lemma exists_divChain_step {n r : ℕ} (hr : r ≤ n) (k : ℕ) (hk : k < r) :
    ∀ (m : ℕ), k + m < r → ∀ (d : Fin r → ℕ), (∀ i, 0 < d i) →
      (∀ i j : Fin r, (i : ℕ) < k → i ≤ j → d i ∣ d j) →
      ∃ (d' : Fin r → ℕ) (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)),
        (∀ i, 0 < d' i) ∧ (∀ i j : Fin r, (i : ℕ) < k → i ≤ j → d' i ∣ d' j) ∧
        (∀ j : Fin r, k ≤ (j : ℕ) → (j : ℕ) ≤ k + m → d' ⟨k, hk⟩ ∣ d' j) ∧
        (diagSpanFn hr d).map e.toLinearMap = diagSpanFn hr d'
  | 0, _, d, hpos, hpref => ⟨d, LinearEquiv.refl ℤ _, hpos, hpref,
      fun j hj1 hj2 ↦ by rw [show j = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)], by simp⟩
  | m + 1, hkm, d, hpos, hpref => by
    obtain ⟨d₁, e₁, hpos₁, hpref₁, hcur₁, hmap₁⟩ :=
      exists_divChain_step hr k hk m (by omega) d hpos hpref
    let i₀ : Fin r := ⟨k, hk⟩; let j₀ : Fin r := ⟨k + (m + 1), hkm⟩
    have hij : i₀ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, j₀] at this
    let d₂ := Function.update (Function.update d₁ j₀ (Nat.lcm (d₁ i₀) (d₁ j₀))) i₀
      (Nat.gcd (d₁ i₀) (d₁ j₀))
    obtain ⟨e₂, hmap₂⟩ := exists_bezoutLinearEquiv_map_diagSpanFn hr d₁ hpos₁ hij
    refine ⟨d₂, e₁.trans e₂, fun l ↦ ?_, fun i j hi hij_le ↦ ?_, fun j hj1 hj2 ↦ ?_, ?_⟩
    · by_cases hli : l = i₀
      · subst hli; simp only [d₂, Function.update_self]; exact Nat.gcd_pos_of_pos_left _ (hpos₁ i₀)
      · by_cases hlj : l = j₀
        · subst hlj; simp only [d₂, Function.update_of_ne hij.symm, Function.update_self]
          exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hpos₁ i₀).ne' (hpos₁ j₀).ne')
        · simp [d₂, hli, hlj, hpos₁ l]
    · have hii₀ : i ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
      have hij₀ : i ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [j₀] at this; omega
      rw [show d₂ i = d₁ i by simp [d₂, hii₀, hij₀]]
      by_cases hji : j = i₀
      · subst hji; simp only [d₂, Function.update_self]
        exact Nat.dvd_gcd (hpref₁ i i₀ hi (by simp [Fin.le_def, i₀]; omega))
          (hpref₁ i j₀ hi (by simp [Fin.le_def, j₀]; omega))
      · by_cases hjj : j = j₀
        · subst hjj; simp only [d₂, Function.update_of_ne hij.symm, Function.update_self]
          exact dvd_trans (hpref₁ i i₀ hi (by simp [Fin.le_def, i₀]; omega)) (Nat.dvd_lcm_left _ _)
        · simp only [d₂, Function.update_of_ne hji, Function.update_of_ne hjj]
          exact hpref₁ i j hi hij_le
    · change d₂ i₀ ∣ d₂ j; rw [show d₂ i₀ = Nat.gcd (d₁ i₀) (d₁ j₀) by simp [d₂]]
      by_cases hji : j = i₀
      · subst hji; simp [d₂]
      · by_cases hjj : j = j₀
        · subst hjj; simp only [d₂, Function.update_of_ne hij.symm, Function.update_self]
          exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _)
        · have hjlt : (j : ℕ) ≤ k + m := by
            have : (j : ℕ) ≠ k + (m + 1) := fun h ↦ hjj (Fin.ext h); omega
          simp only [d₂, Function.update_of_ne hji, Function.update_of_ne hjj]
          exact dvd_trans (Nat.gcd_dvd_left _ _) (hcur₁ j hj1 hjlt)
    · rw [show (e₁.trans e₂).toLinearMap = e₂.toLinearMap.comp e₁.toLinearMap from rfl,
        Submodule.map_comp, hmap₁]; exact hmap₂

private lemma exists_divChain_of_pos_diag {n r : ℕ} (hr : r ≤ n) (d : Fin r → ℕ)
    (hpos : ∀ i, 0 < d i) :
    ∃ (d' : Fin r → ℕ) (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)),
      (∀ i, 0 < d' i) ∧ (∀ i j : Fin r, i ≤ j → d' i ∣ d' j) ∧
      (diagSpanFn hr d).map e.toLinearMap = diagSpanFn hr d' := by
  have hmain : ∀ k ≤ r, ∃ (d' : Fin r → ℕ) (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)),
      (∀ i, 0 < d' i) ∧ (∀ i j : Fin r, (i : ℕ) < k → i ≤ j → d' i ∣ d' j) ∧
      (diagSpanFn hr d).map e.toLinearMap = diagSpanFn hr d' := by
    intro k; induction k with
    | zero => intro _; exact ⟨d, LinearEquiv.refl ℤ _, hpos, fun _ _ hi _ ↦ absurd hi (by omega),
        by simp⟩
    | succ k ih =>
      intro hkr; obtain ⟨d₁, e₁, hpos₁, hpref₁, hmap₁⟩ := ih (by omega)
      obtain ⟨d₂, e₂, hpos₂, hpref₂, hcur₂, hmap₂⟩ :=
        exists_divChain_step hr k (by omega) (r - 1 - k) (by omega) d₁ hpos₁ hpref₁
      refine ⟨d₂, e₁.trans e₂, hpos₂, fun i j hi hij ↦ ?_, ?_⟩
      · by_cases hik : (i : ℕ) < k
        · exact hpref₂ i j hik hij
        · rw [show i = ⟨k, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hcur₂ j (by rw [Fin.le_def] at hij; omega) (by omega)
      · rw [show (e₁.trans e₂).toLinearMap = e₂.toLinearMap.comp e₁.toLinearMap from rfl,
          Submodule.map_comp, hmap₁, hmap₂]
  obtain ⟨d', e, hpos', hpref', hmap'⟩ := hmain r le_rfl
  exact ⟨d', e, hpos', fun i j hij ↦ hpref' i j i.isLt hij, hmap'⟩

private lemma exists_perm_extend_fin {r n : ℕ} (hr : r ≤ n) (f : Fin r ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin r, σ (Fin.castLE hr i) = f i := by
  let S := Finset.univ.image (Fin.castLE hr); let T := Finset.univ.image f
  have hS : S.card = r := by rw [Finset.card_image_of_injective _ (Fin.castLE_injective hr),
    Finset.card_fin]
  have hT : T.card = r := by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  let eCompl : { j : Fin n // j ∉ S } ≃ { j : Fin n // j ∉ T } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, hS, hT])
  let g : Fin n → Fin n := fun j ↦ if hj : (j : ℕ) < r then f ⟨j, hj⟩ else (eCompl ⟨j, by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; have := congrArg Fin.val hi; simp only [Fin.val_castLE] at this; omega⟩).val
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_),
    fun i ↦ by simp [g, i.isLt]⟩
  by_cases hx : (x : ℕ) < r <;> by_cases hy : (y : ℕ) < r
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    exact Fin.ext (by simpa using congrArg Fin.val (f.injective hxy))
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    have hmem : f ⟨x, hx⟩ ∈ T := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
    exact absurd (hxy ▸ hmem) (eCompl _).property
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    have hmem : f ⟨y, hy⟩ ∈ T := Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
    exact absurd (hxy.symm ▸ hmem) (eCompl _).property
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (eCompl.injective (Subtype.ext hxy))

private lemma exists_snfChain_aux {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    ∃ (d : List ℕ), (∀ x ∈ d, 0 < x) ∧ d.IsChain (· ∣ ·) ∧
      ∃ (hd : d.length ≤ n) (γ : Matrix.GeneralLinearGroup (Fin n) ℤ),
        M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = diagSpan d hd := by
  classical
  obtain ⟨r, snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin n)) M
  have hr : r ≤ n := by simpa using Fintype.card_le_of_injective snf.f snf.f.injective
  obtain ⟨σ, hσ⟩ := exists_perm_extend_fin hr snf.f
  let e₁ := (snf.bM.reindex σ.symm).equiv (Pi.basisFun ℤ (Fin n)) (Equiv.refl (Fin n))
  let d₀ : Fin r → ℕ := fun i ↦ (snf.a i).natAbs
  have hpos₀ : ∀ i : Fin r, 0 < d₀ i := fun i ↦ Int.natAbs_pos.mpr fun h0 ↦ by
    have hbne : (snf.bN i : Fin n → ℤ) ≠ 0 := fun h ↦ snf.bN.ne_zero i (Subtype.ext h)
    rw [snf.snf i, h0, zero_smul] at hbne; exact hbne rfl
  have hmap₁ : M.map e₁.toLinearMap = diagSpanFn hr d₀ := by
    have hMspan : M = Submodule.span ℤ (Set.range fun i : Fin r ↦ (snf.bN i : Fin n → ℤ)) := by
      have h0 := congrArg (Submodule.map M.subtype) snf.bN.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h0
      exact h0.symm
    have hgen : ∀ i : Fin r, e₁ (snf.bN i : Fin n → ℤ) = snf.a i • basisVec (Fin.castLE hr i) :=
      fun i ↦ by
        rw [snf.snf i, map_smul, show snf.bM (snf.f i) = (snf.bM.reindex σ.symm)
          (Fin.castLE hr i) by simp [hσ i],
          show e₁ ((snf.bM.reindex σ.symm) (Fin.castLE hr i)) =
            Pi.basisFun ℤ (Fin n) (Equiv.refl (Fin n) (Fin.castLE hr i)) by
              exact Module.Basis.equiv_apply _ _ _ _]
        ext k; simp [basisVec, Pi.basisFun_apply]
    rw [hMspan, Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; change e₁ (snf.bN i : Fin n → ℤ) ∈ diagSpanFn hr d₀
      rw [hgen i, ← diagSpan_ofFn hr d₀, mem_diagSpan_iff]; refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
      · set k₀ : Fin r := ⟨k.val, by simpa using k.isLt⟩
        rw [show (List.ofFn d₀)[k] = d₀ k₀ by simp [k₀],
          show Fin.castLE (by simpa using hr) k = Fin.castLE hr k₀ from Fin.ext rfl]
        simp only [Pi.smul_apply, smul_eq_mul, basisVec_apply]
        by_cases hki : k₀ = i
        · subst hki; simp only [↓reduceIte, mul_one, d₀]; exact Int.natAbs_dvd_self
        · simp [show Fin.castLE hr k₀ ≠ Fin.castLE hr i from
            fun h ↦ hki (Fin.ext (by simpa using congrArg Fin.val h))]
      · simp [show j ≠ Fin.castLE hr i from fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castLE] at this
          simp only [List.length_ofFn] at hj; omega]
    · rintro _ ⟨i, rfl⟩
      have hmem : snf.a i • basisVec (Fin.castLE hr i) ∈
          Submodule.span ℤ (Set.range (⇑e₁ ∘ fun k : Fin r ↦ (snf.bN k : Fin n → ℤ))) := by
        rw [← hgen i]; exact Submodule.subset_span ⟨i, rfl⟩
      rcases Int.natAbs_eq (snf.a i) with hpos_eq | hneg_eq
      · change ((d₀ i : ℤ) • basisVec (Fin.castLE hr i)) ∈ _; dsimp only [d₀]; rwa [← hpos_eq]
      · have hneg : ((d₀ i : ℤ) • basisVec (Fin.castLE hr i)) =
            -(snf.a i • basisVec (Fin.castLE hr i)) := by
          ext k; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, d₀]
          rw [show ((snf.a i).natAbs : ℤ) = -(snf.a i) by linarith [hneg_eq], neg_mul]
        change ((d₀ i : ℤ) • basisVec (Fin.castLE hr i)) ∈ _
        rw [hneg]; exact Submodule.neg_mem _ hmem
  obtain ⟨d', e₂, hpos', hdvd', hmap₂⟩ := exists_divChain_of_pos_diag hr d₀ hpos₀
  refine ⟨List.ofFn d', ?_, ?_, by simpa using hr, glOfLinearEquiv (e₁.trans e₂), ?_⟩
  · intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact hpos' i
  · rw [List.isChain_iff_getElem]; intro i hi
    simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
    exact hdvd' ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.le_def])
  · rw [glOfLinearEquiv_mulVecLin,
      show (e₁.trans e₂).toLinearMap = e₂.toLinearMap.comp e₁.toLinearMap from rfl,
      Submodule.map_comp, hmap₁, hmap₂, ← diagSpan_ofFn hr d']

/-! ### Positive divisibility chains and finite-quotient uniqueness -/

private lemma pos_dvd_chain_all_one_lt :
    ∀ {l : List ℕ} {a : ℕ}, 1 < a → (∀ x ∈ a :: l, 0 < x) → (a :: l).IsChain (· ∣ ·) →
      ∀ x ∈ a :: l, 1 < x
  | [], _, ha, _, _, x, hx => by simp only [List.mem_singleton] at hx; rwa [hx]
  | b :: l, a, ha, hpos, hch, x, hx => by
    have hb : 1 < b := lt_of_lt_of_le ha
      (Nat.le_of_dvd (hpos b (by simp)) (List.isChain_cons_cons.mp hch).1)
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact pos_dvd_chain_all_one_lt hb (fun y hy ↦ hpos y (List.mem_cons_of_mem a hy))
        hch.tail x hx'

private lemma pos_dvd_chain_eq_replicate_append_filter :
    ∀ {d : List ℕ}, (∀ x ∈ d, 0 < x) → d.IsChain (· ∣ ·) →
      d = List.replicate (d.length - (d.filter (1 < ·)).length) 1 ++ d.filter (1 < ·)
  | [], _, _ => rfl
  | a :: l, hpos, hch => by
    have ha : 0 < a := hpos a (by simp)
    by_cases h1 : 1 < a
    · have hfilt : (a :: l).filter (1 < ·) = a :: l :=
        List.filter_eq_self.mpr fun x hx ↦ by simpa using pos_dvd_chain_all_one_lt h1 hpos hch x hx
      rw [hfilt, Nat.sub_self, List.replicate_zero, List.nil_append]
    · have ha1 : a = 1 := by omega
      subst ha1
      have ih := pos_dvd_chain_eq_replicate_append_filter
        (fun x hx ↦ hpos x (List.mem_cons_of_mem 1 hx)) hch.tail
      have hlen_le : (l.filter (1 < ·)).length ≤ l.length := List.length_filter_le _ _
      rw [show (1 :: l).filter (1 < ·) = l.filter (1 < ·) by simp, List.length_cons,
        show l.length + 1 - (l.filter (1 < ·)).length =
          (l.length - (l.filter (1 < ·)).length) + 1 by omega,
        List.replicate_succ, List.cons_append, ← ih]

private lemma prod_filter_one_lt_eq_prod :
    ∀ {d : List ℕ}, (∀ x ∈ d, 0 < x) → (d.filter (1 < ·)).prod = d.prod
  | [], _ => rfl
  | a :: l, hpos => by
    have ha : 0 < a := hpos a (by simp)
    have ih := prod_filter_one_lt_eq_prod (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
    by_cases h1 : 1 < a
    · simp [h1, ih]
    · have ha1 : a = 1 := by omega
      subst ha1; simp [ih]

private lemma list_prod_pos {d : List ℕ} (hpos : ∀ x ∈ d, 0 < x) : 0 < d.prod :=
  Nat.pos_of_ne_zero (List.prod_ne_zero fun h0 ↦ absurd (hpos 0 h0) (lt_irrefl 0))

private lemma isInvariantFactorChain_filter_one_lt {d : List ℕ}
    (hpos : ∀ x ∈ d, 0 < x) (hch : d.IsChain (· ∣ ·)) :
    AddCommGroup.IsInvariantFactorChain (d.filter (1 < ·)) := by
  rw [AddCommGroup.isInvariantFactorChain_iff]
  refine ⟨fun x hx ↦ by simpa using (List.mem_filter.mp hx).2, ?_⟩
  have hch' : (List.replicate (d.length - (d.filter (1 < ·)).length) 1 ++
      d.filter (1 < ·)).IsChain (· ∣ ·) :=
    pos_dvd_chain_eq_replicate_append_filter hpos hch ▸ hch
  simpa using hch'.drop (d.length - (d.filter (1 < ·)).length)

private lemma isInvariantFactorChain_filter_append_replicate {d : List ℕ}
    (hpos : ∀ x ∈ d, 0 < x) (hch : d.IsChain (· ∣ ·)) {m k : ℕ}
    (hm : 1 < m) (hdvd : ∀ x ∈ d, x ∣ m) :
    AddCommGroup.IsInvariantFactorChain (d.filter (1 < ·) ++ List.replicate k m) := by
  rw [AddCommGroup.isInvariantFactorChain_iff]
  refine ⟨fun x hx ↦ ?_, List.IsChain.append
    ((AddCommGroup.isInvariantFactorChain_iff.mp
      (isInvariantFactorChain_filter_one_lt hpos hch)).2)
    (List.isChain_replicate_of_rel _ (dvd_refl m)) fun x hx y hy ↦ ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact by simpa using (List.mem_filter.mp hx).2
    · rw [List.mem_replicate] at hx; exact hx.2 ▸ hm
  · rw [(List.mem_replicate.mp (List.mem_of_head? hy)).2]
    exact hdvd x (List.mem_filter.mp (List.mem_of_getLast? hx)).1

private lemma zmod_congr_symm_eq {α : Type*} {F : α → ℕ} {a b : α} (hab : a = b)
    {k : ℕ} (ha : F a = k) (hb : F b = k) (u : ∀ x, ZMod (F x)) :
    (ZMod.ringEquivCongr hb).symm (ZMod.ringEquivCongr ha (u a)) = u b := by
  subst hab; exact (ZMod.ringEquivCongr ha).symm_apply_apply (u a)

private lemma zmod_congr_apply_symm_eq {α : Type*} {F : α → ℕ} {a b : α} (hab : a = b)
    {k : ℕ} (ha : k = F a) (hb : k = F b) (u : ∀ x, ZMod (F x)) :
    ZMod.ringEquivCongr hb ((ZMod.ringEquivCongr ha).symm (u a)) = u b := by
  subst hab; exact (ZMod.ringEquivCongr ha).apply_symm_apply (u a)

private lemma pi_zmod_drop_leading_ones {n : ℕ} {d : List ℕ} (hd : d.length ≤ n)
    (hpos : ∀ x ∈ d, 0 < x) (hch : d.IsChain (· ∣ ·)) {m : ℕ} :
    let d' := d.filter (1 < ·) ++ List.replicate (n - d.length) m
    Nonempty ((∀ j : Fin n, ZMod (if hj : (j : ℕ) < d.length then d[j] else m)) ≃+
      (∀ i : Fin d'.length, ZMod d'[i])) := by
  intro d'
  set c : ℕ := d.length - (d.filter (1 < ·)).length
  have hEq : d = List.replicate c 1 ++ d.filter (1 < ·) :=
    pos_dvd_chain_eq_replicate_append_filter hpos hch
  have hflen : (d.filter (1 < ·)).length ≤ d.length := List.length_filter_le _ _
  have hclen : c + d'.length = n := by
    simp only [d', List.length_append, List.length_replicate, c]; omega
  have hval_lt : ∀ j : Fin n, (j : ℕ) < c →
      (if hj : (j : ℕ) < d.length then d[j] else m) = 1 := fun j hj ↦ by
    have hj' : (j : ℕ) < d.length := by omega
    simp only [hj', ↓reduceDIte]
    have hidx : d[j] = (List.replicate c 1 ++ d.filter (1 < ·))[(j : ℕ)]'(hEq ▸ hj') := by
      congr 1
    rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate] at hidx; exact hidx
  have hval_ge : ∀ i : Fin d'.length,
      (if hj : c + (i : ℕ) < d.length then d[c + (i : ℕ)] else m) = d'[i] := fun i ↦ by
    by_cases hi : (i : ℕ) < (d.filter (1 < ·)).length
    · have hci : c + (i : ℕ) < d.length := by omega
      simp only [hci, ↓reduceDIte]
      have hidx : d[c + (i : ℕ)]'hci =
          (List.replicate c 1 ++ d.filter (1 < ·))[c + (i : ℕ)]'(hEq ▸ hci) := by congr 1
      rw [hidx, List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.add_sub_cancel_left]
      exact (List.getElem_append_left hi (bs := List.replicate (n - d.length) m)).symm
    · have hci : ¬ (c + (i : ℕ) < d.length) := by omega
      simp only [hci, ↓reduceDIte]
      change m = (d.filter (1 < ·) ++ List.replicate (n - d.length) m)[i.val]
      rw [List.getElem_append_right (by omega : (d.filter (1 < ·)).length ≤ (i : ℕ)),
        List.getElem_replicate]
  refine ⟨{
    toFun := fun f i ↦ ZMod.ringEquivCongr (hval_ge i) (f ⟨c + i, by omega⟩)
    invFun := fun g j ↦ if hj : (j : ℕ) < c then 0 else
      let i₀ : Fin d'.length := ⟨(j : ℕ) - c, by omega⟩
      (ZMod.ringEquivCongr (by
        have h1 := hval_ge i₀; have h2 : c + (i₀ : ℕ) = (j : ℕ) := by dsimp [i₀]; omega
        rw [← h1]; simp only [h2]; rfl)).symm (g i₀)
    map_add' := fun _ _ ↦ by ext i; simp
    left_inv := fun f ↦ by
      ext j; by_cases hj : (j : ℕ) < c
      · simp only [hj, ↓reduceDIte]
        have : Subsingleton (ZMod (if hj' : (j : ℕ) < d.length then d[j] else m)) := by
          rw [hval_lt j hj]; infer_instance
        exact Subsingleton.elim _ _
      · simp only [hj, ↓reduceDIte]
        let i₀ : Fin d'.length := ⟨(j : ℕ) - c, by omega⟩
        have h1 := hval_ge i₀; have h2 : c + (i₀ : ℕ) = (j : ℕ) := by dsimp [i₀]; omega
        have hb : (if h : (j : ℕ) < d.length then d[j] else m) = d'[i₀] := by
          rw [← h1]; simp only [h2]; rfl
        exact zmod_congr_symm_eq (F := fun k : Fin n ↦ if h : (k : ℕ) < d.length then d[k] else m)
          (a := ⟨c + (i₀ : ℕ), by omega⟩) (b := j) (Fin.ext (by dsimp [i₀]; omega)) h1 hb f
    right_inv := fun g ↦ by
      ext i; simp only [show ¬ (c + (i : ℕ) < c) by omega, ↓reduceDIte]
      exact zmod_congr_apply_symm_eq (F := fun k : Fin d'.length ↦ d'[k])
        (Fin.ext (by dsimp; omega)) _ (hval_ge i) g }⟩

private lemma finite_quotient_diagSpan_sup_smul {n : ℕ} {d : List ℕ} (hd : d.length ≤ n)
    {m : ℕ} (hm : 0 < m) :
    Finite ((Fin n → ℤ) ⧸
      (diagSpan d hd ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup) := by
  obtain ⟨e⟩ := nonempty_quotient_diagSpan_sup_smul_addEquiv d hd m
  have : ∀ j : Fin n, NeZero (if hj : (j : ℕ) < d.length then Nat.gcd m d[j] else m) := fun j ↦ by
    by_cases hj : (j : ℕ) < d.length
    · simp only [hj, ↓reduceDIte]; exact ⟨(Nat.gcd_pos_of_pos_left _ hm).ne'⟩
    · simp only [hj, ↓reduceDIte]; exact ⟨hm.ne'⟩
  exact Finite.of_equiv _ e.symm.toEquiv

private lemma invariantFactors_quotient_diagSpan_sup_smul {n : ℕ} {d : List ℕ}
    (hd : d.length ≤ n) (hpos : ∀ x ∈ d, 0 < x) (hch : d.IsChain (· ∣ ·))
    {m : ℕ} (hm : 1 < m) (hdvd : ∀ x ∈ d, x ∣ m) :
    let _ := finite_quotient_diagSpan_sup_smul hd (by omega : 0 < m)
    AddCommGroup.invariantFactors ((Fin n → ℤ) ⧸
        (diagSpan d hd ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup) =
      d.filter (1 < ·) ++ List.replicate (n - d.length) m := by
  let _ := finite_quotient_diagSpan_sup_smul hd (by omega : 0 < m)
  obtain ⟨e₁⟩ := nonempty_quotient_diagSpan_sup_smul_addEquiv d hd m
  have hgcd : ∀ j : Fin n,
      (if hj : (j : ℕ) < d.length then Nat.gcd m d[j] else m) =
      (if hj : (j : ℕ) < d.length then d[j] else m) := fun j ↦ by
    by_cases hj : (j : ℕ) < d.length
    · simp only [hj, ↓reduceDIte]; exact Nat.gcd_eq_right (hdvd d[j] (List.getElem_mem hj))
    · simp [hj]
  let e₂ : (∀ j : Fin n, ZMod (if hj : (j : ℕ) < d.length then Nat.gcd m d[j] else m)) ≃+
      (∀ j : Fin n, ZMod (if hj : (j : ℕ) < d.length then d[j] else m)) :=
    AddEquiv.piCongrRight fun j ↦ (ZMod.ringEquivCongr (hgcd j)).toAddEquiv
  obtain ⟨e₃⟩ := pi_zmod_drop_leading_ones hd hpos hch (m := m)
  rw [AddCommGroup.invariantFactors_eq_iff]
  exact ⟨isInvariantFactorChain_filter_append_replicate hpos hch hm hdvd, ⟨(e₁.trans e₂).trans e₃⟩⟩

private lemma eq_of_forall_diagSpan_quotient_smul_addEquiv {n : ℕ} {d e : List ℕ}
    (hd : d.length ≤ n) (hpos_d : ∀ x ∈ d, 0 < x) (hch_d : d.IsChain (· ∣ ·))
    (he : e.length ≤ n) (hpos_e : ∀ x ∈ e, 0 < x) (hch_e : e.IsChain (· ∣ ·))
    (h : ∀ m : ℕ, 0 < m →
      Nonempty (((Fin n → ℤ) ⧸
          (diagSpan d hd ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup) ≃+
        ((Fin n → ℤ) ⧸
          (diagSpan e he ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup))) :
    d = e := by
  have hd_pos := list_prod_pos hpos_d; have he_pos := list_prod_pos hpos_e
  let m : ℕ := 2 * d.prod * e.prod
  have hm_eq : m = 2 * (d.prod * e.prod) := by dsimp [m]; ring
  have hm : 1 < m := by have := Nat.mul_pos hd_pos he_pos; omega
  have hd_dvd : ∀ x ∈ d, x ∣ m := fun x hx ↦
    dvd_trans (List.dvd_prod hx) ⟨2 * e.prod, by dsimp [m]; ring⟩
  have he_dvd : ∀ x ∈ e, x ∣ m := fun x hx ↦
    dvd_trans (List.dvd_prod hx) ⟨2 * d.prod, by dsimp [m]; ring⟩
  have hlt : ∀ {l : List ℕ}, (∀ x ∈ l, x ∣ d.prod * e.prod) → ∀ x ∈ l, x < m := fun h x hx ↦ by
    have := Nat.le_of_dvd (Nat.mul_pos hd_pos he_pos) (h x hx); omega
  obtain ⟨eqv⟩ := h m (by omega)
  have hinv := @AddCommGroup.invariantFactors_congr _ _ _ _
    (finite_quotient_diagSpan_sup_smul hd (by omega : 0 < m))
    (finite_quotient_diagSpan_sup_smul he (by omega : 0 < m)) eqv
  rw [invariantFactors_quotient_diagSpan_sup_smul hd hpos_d hch_d hm hd_dvd,
    invariantFactors_quotient_diagSpan_sup_smul he hpos_e hch_e hm he_dvd] at hinv
  have hfilt : d.filter (1 < ·) = e.filter (1 < ·) := by
    have hcongr := congrArg (List.filter (· < m)) hinv
    have hrep : ∀ k, (List.replicate k m).filter (· < m) = [] := fun k ↦
      List.filter_eq_nil_iff.mpr fun x hx ↦ by rw [List.mem_replicate] at hx; simp [hx.2]
    have hd_f : (d.filter (1 < ·)).filter (· < m) = d.filter (1 < ·) :=
      List.filter_eq_self.mpr fun x hx ↦ by
        simpa using hlt (fun y hy ↦ dvd_mul_of_dvd_left (List.dvd_prod hy) _) x
          (List.mem_filter.mp hx).1
    have he_f : (e.filter (1 < ·)).filter (· < m) = e.filter (1 < ·) :=
      List.filter_eq_self.mpr fun x hx ↦ by
        simpa using hlt (fun y hy ↦ dvd_mul_of_dvd_right (List.dvd_prod hy) _) x
          (List.mem_filter.mp hx).1
    simpa [List.filter_append, hrep, hd_f, he_f] using hcongr
  rw [hfilt] at hinv
  have hlen_sub : n - d.length = n - e.length := by
    simpa using congrArg List.length (List.append_cancel_left hinv)
  rw [pos_dvd_chain_eq_replicate_append_filter hpos_d hch_d,
    pos_dvd_chain_eq_replicate_append_filter hpos_e hch_e, show d.length = e.length by omega, hfilt]

private lemma quotient_sup_smul_addEquiv_map_glInt {n : ℕ} (M : Submodule ℤ (Fin n → ℤ))
    (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) (m : ℕ) :
    Nonempty (((Fin n → ℤ) ⧸ (M ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup) ≃+
      ((Fin n → ℤ) ⧸
        (M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin ⊔
          (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup)) := by
  let e := linearEquivOfGL γ
  have hmap : (M ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).map e.toLinearMap =
      M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
    rw [Submodule.map_sup, map_zsmul_top, linearEquivOfGL_toLinearMap]
  exact ⟨(Submodule.Quotient.equiv _ _ e hmap).toAddEquiv⟩

end Submodule

public section

namespace Submodule

/-! ### Public API: Smith normal form divisibility chain and `GL_n(ℤ)`-orbits -/

/-- The canonical Smith normal form divisibility chain `1 ≤ d₁ ∣ d₂ ∣ ⋯ ∣ dᵣ` (`r ≤ n`)
associated to a `ℤ`-submodule `M` of `Fin n → ℤ`. -/
noncomputable def snfChain {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) : List ℕ :=
  (exists_snfChain_aux M).choose

/-- Every entry in `M.snfChain` is strictly positive. -/
theorem pos_of_mem_snfChain {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) {x : ℕ}
    (hx : x ∈ M.snfChain) : 0 < x :=
  (exists_snfChain_aux M).choose_spec.1 x hx

/-- The entries of `M.snfChain` form a divisibility chain `d₁ ∣ d₂ ∣ ⋯ ∣ dᵣ`. -/
theorem isChain_dvd_snfChain {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    M.snfChain.IsChain (· ∣ ·) :=
  (exists_snfChain_aux M).choose_spec.2.1

/-- The length of `M.snfChain` is at most the ambient dimension `n`. -/
theorem snfChain_length_le {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    M.snfChain.length ≤ n :=
  (exists_snfChain_aux M).choose_spec.2.2.choose

/-- Every `ℤ`-submodule `M ≤ (Fin n → ℤ)` is mapped by some `γ ∈ GL_n(ℤ)` onto the diagonal
sublattice spanned by `M.snfChain`. -/
theorem exists_glInt_map_eq_snfSpan {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
      M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin =
        Submodule.span ℤ (Set.range fun i : Fin M.snfChain.length ↦
          (M.snfChain[i] : ℤ) • Pi.single (Fin.castLE M.snfChain_length_le i) (1 : ℤ)) :=
  (exists_snfChain_aux M).choose_spec.2.2.choose_spec

/-- Uniqueness characterization of `Submodule.snfChain`: a list `d` equals `M.snfChain` if and only
if `d` is a positive divisibility chain of length at most `n` whose diagonal lattice lies in the
`GL_n(ℤ)`-orbit of `M`. -/
theorem snfChain_eq_iff {n : ℕ} {M : Submodule ℤ (Fin n → ℤ)} {d : List ℕ} :
    M.snfChain = d ↔
      (∀ x ∈ d, 0 < x) ∧ d.IsChain (· ∣ ·) ∧
      ∃ (hd : d.length ≤ n) (γ : Matrix.GeneralLinearGroup (Fin n) ℤ),
        M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin =
          Submodule.span ℤ (Set.range fun i : Fin d.length ↦
            (d[i] : ℤ) • Pi.single (Fin.castLE hd i) (1 : ℤ)) := by
  constructor
  · rintro rfl
    exact ⟨fun _ hx ↦ M.pos_of_mem_snfChain hx, M.isChain_dvd_snfChain,
      M.snfChain_length_le, M.exists_glInt_map_eq_snfSpan⟩
  · rintro ⟨hpos, hch, hd, γ, hγ⟩
    obtain ⟨γ₀, hγ₀⟩ := M.exists_glInt_map_eq_snfSpan
    refine eq_of_forall_diagSpan_quotient_smul_addEquiv M.snfChain_length_le
      (fun _ hx ↦ M.pos_of_mem_snfChain hx) M.isChain_dvd_snfChain hd hpos hch (fun m _ ↦ ?_)
    obtain ⟨e₁⟩ := quotient_sup_smul_addEquiv_map_glInt M γ₀ m
    obtain ⟨e₂⟩ := quotient_sup_smul_addEquiv_map_glInt M γ m
    rw [show M.map (γ₀ : Matrix (Fin n) (Fin n) ℤ).mulVecLin =
      diagSpan M.snfChain M.snfChain_length_le from hγ₀] at e₁
    rw [show M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = diagSpan d hd from hγ] at e₂
    exact ⟨e₁.symm.trans e₂⟩

/-- The Smith normal form chain is invariant under the action of `GL_n(ℤ)`. -/
theorem snfChain_map_glInt {n : ℕ} (M : Submodule ℤ (Fin n → ℤ))
    (γ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin).snfChain = M.snfChain := by
  rw [snfChain_eq_iff]; obtain ⟨γ₀, hγ₀⟩ := M.exists_glInt_map_eq_snfSpan
  refine ⟨fun _ hx ↦ M.pos_of_mem_snfChain hx, M.isChain_dvd_snfChain,
    M.snfChain_length_le, γ₀ * γ⁻¹, ?_⟩
  rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Matrix.GeneralLinearGroup.coe_mul,
    mul_assoc, inv_mul_cancel, mul_one]; exact hγ₀

/-- Two `ℤ`-submodules of `Fin n → ℤ` with the same Smith normal form chain lie in the same
`GL_n(ℤ)`-orbit. -/
theorem exists_glInt_map_eq_of_snfChain_eq {n : ℕ} {M N : Submodule ℤ (Fin n → ℤ)}
    (h : M.snfChain = N.snfChain) :
    ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
      M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = N := by
  obtain ⟨γ₁, hγ₁⟩ := M.exists_glInt_map_eq_snfSpan
  obtain ⟨γ₂, hγ₂⟩ := N.exists_glInt_map_eq_snfSpan
  refine ⟨γ₂⁻¹ * γ₁, ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVecLin_mul, Submodule.map_comp, hγ₁]
  have hdiag : diagSpan M.snfChain M.snfChain_length_le =
      diagSpan N.snfChain N.snfChain_length_le :=
    (by rintro d _ hd₁ hd₂ rfl; rfl :
      ∀ (d₁ d₂ : List ℕ) (hd₁ : d₁.length ≤ n) (hd₂ : d₂.length ≤ n),
        d₁ = d₂ → diagSpan d₁ hd₁ = diagSpan d₂ hd₂) _ _ _ _ h
  have h₂ : diagSpan N.snfChain N.snfChain_length_le =
      N.map (γ₂ : Matrix (Fin n) (Fin n) ℤ).mulVecLin := hγ₂.symm
  change (diagSpan M.snfChain M.snfChain_length_le).map _ = N
  rw [hdiag, h₂, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.mulVecLin_one, Submodule.map_id]

/-- Two `ℤ`-submodules of `Fin n → ℤ` have the same Smith normal form chain if and only if they
lie in the same `GL_n(ℤ)`-orbit. -/
theorem snfChain_eq_iff_exists_glInt_map_eq {n : ℕ} {M N : Submodule ℤ (Fin n → ℤ)} :
    M.snfChain = N.snfChain ↔
      ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
        M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = N :=
  ⟨exists_glInt_map_eq_of_snfChain_eq, fun ⟨γ, hγ⟩ ↦ by rw [← hγ, snfChain_map_glInt]⟩

/-- The quotient `(Fin n → ℤ) ⧸ M` splits additively as the product of cyclic groups determined by
`M.snfChain` and a free abelian group of rank `n - M.snfChain.length`. -/
theorem nonempty_quotient_addEquiv_snfChain {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    Nonempty (((Fin n → ℤ) ⧸ M.toAddSubgroup) ≃+
      (∀ i : Fin M.snfChain.length, ZMod M.snfChain[i]) × (Fin (n - M.snfChain.length) → ℤ)) := by
  obtain ⟨γ, hγ⟩ := M.exists_glInt_map_eq_snfSpan
  have hmap : M.map (linearEquivOfGL γ).toLinearMap = diagSpan M.snfChain M.snfChain_length_le := by
    rw [linearEquivOfGL_toLinearMap]; exact hγ
  obtain ⟨e₂⟩ := nonempty_quotient_diagSpan_addEquiv M.snfChain M.snfChain_length_le
  exact ⟨(Submodule.Quotient.equiv _ _ (linearEquivOfGL γ) hmap).toAddEquiv.trans e₂⟩

/-- Profinite / finite-quotient invariance of `snfChain`: if the quotients
`(Fin n → ℤ) ⧸ (M ⊔ (m : ℤ) • ⊤)` and `(Fin n → ℤ) ⧸ (N ⊔ (m : ℤ) • ⊤)` are additively isomorphic
for every `m > 0`, then `M` and `N` have the same Smith normal form chain (and hence lie in the
same `GL_n(ℤ)`-orbit). -/
theorem snfChain_eq_of_forall_quotient_smul_addEquiv {n : ℕ} {M N : Submodule ℤ (Fin n → ℤ)}
    (h : ∀ m : ℕ, 0 < m →
      Nonempty (((Fin n → ℤ) ⧸ (M ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup) ≃+
        ((Fin n → ℤ) ⧸ (N ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup))) :
    M.snfChain = N.snfChain := by
  obtain ⟨γ₁, hγ₁⟩ := M.exists_glInt_map_eq_snfSpan
  obtain ⟨γ₂, hγ₂⟩ := N.exists_glInt_map_eq_snfSpan
  refine eq_of_forall_diagSpan_quotient_smul_addEquiv
    M.snfChain_length_le (fun _ hx ↦ M.pos_of_mem_snfChain hx) M.isChain_dvd_snfChain
    N.snfChain_length_le (fun _ hx ↦ N.pos_of_mem_snfChain hx) N.isChain_dvd_snfChain
    fun m hm ↦ ?_
  obtain ⟨e₁⟩ := quotient_sup_smul_addEquiv_map_glInt M γ₁ m
  obtain ⟨e₂⟩ := quotient_sup_smul_addEquiv_map_glInt N γ₂ m
  obtain ⟨e₃⟩ := h m hm
  rw [show M.map (γ₁ : Matrix (Fin n) (Fin n) ℤ).mulVecLin =
    diagSpan M.snfChain M.snfChain_length_le from hγ₁] at e₁
  rw [show N.map (γ₂ : Matrix (Fin n) (Fin n) ℤ).mulVecLin =
    diagSpan N.snfChain N.snfChain_length_le from hγ₂] at e₂
  exact ⟨(e₁.symm.trans e₃).trans e₂⟩

/-! ### Finite-index sublattices, invariant factors, and `GL_n(ℤ)`-invariance -/

/-- A `ℤ`-submodule `M ≤ (Fin n → ℤ)` has finite index if and only if its Smith normal form chain
has full length `n`. -/
theorem finiteIndex_iff_snfChain_length_eq {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    M.toAddSubgroup.FiniteIndex ↔ M.snfChain.length = n := by
  obtain ⟨e⟩ := M.nonempty_quotient_addEquiv_snfChain
  constructor
  · intro _
    have hfin' : Finite ((∀ i : Fin M.snfChain.length, ZMod M.snfChain[i]) ×
        (Fin (n - M.snfChain.length) → ℤ)) :=
      Finite.of_equiv _ (e.toEquiv.trans (Equiv.refl _))
    by_contra hne
    have hlt : 0 < n - M.snfChain.length := by have := M.snfChain_length_le; omega
    have : Nonempty (Fin (n - M.snfChain.length)) := ⟨⟨0, hlt⟩⟩
    exact @not_finite _ (infinite_prod.mpr (Or.inr ⟨⟨0⟩, inferInstance⟩)) hfin'
  · intro hlen
    have : ∀ i : Fin M.snfChain.length, NeZero M.snfChain[i] := fun i ↦
      ⟨(M.pos_of_mem_snfChain (List.getElem_mem i.isLt)).ne'⟩
    have : Finite (Fin (n - M.snfChain.length) → ℤ) := by rw [hlen, Nat.sub_self]; infer_instance
    have : Finite ((Fin n → ℤ) ⧸ M.toAddSubgroup) := Finite.of_equiv _ e.symm.toEquiv
    exact AddSubgroup.finiteIndex_of_finite_quotient

/-- A finite-index `ℤ`-submodule of `Fin n → ℤ` has Smith normal form chain of length `n`. -/
theorem snfChain_length_eq_of_finiteIndex {n : ℕ} (M : Submodule ℤ (Fin n → ℤ))
    [M.toAddSubgroup.FiniteIndex] : M.snfChain.length = n :=
  (M.finiteIndex_iff_snfChain_length_eq).mp inferInstance

/-- For a finite-index `ℤ`-submodule `M ≤ (Fin n → ℤ)`, the invariant factors of the finite
abelian quotient `(Fin n → ℤ) ⧸ M` are obtained from `M.snfChain` by removing the `1` entries. -/
theorem invariantFactors_quotient_of_snfChain {n : ℕ} (M : Submodule ℤ (Fin n → ℤ))
    [M.toAddSubgroup.FiniteIndex] :
    AddCommGroup.invariantFactors ((Fin n → ℤ) ⧸ M.toAddSubgroup) =
      M.snfChain.filter (1 < ·) := by
  have hlen : M.snfChain.length = n := M.snfChain_length_eq_of_finiteIndex
  have hpos : ∀ x ∈ M.snfChain, 0 < x := fun _ hx ↦ M.pos_of_mem_snfChain hx
  let m : ℕ := 2 * M.snfChain.prod
  have hm : 1 < m := by have := list_prod_pos hpos; omega
  have hdvd : ∀ x ∈ M.snfChain, x ∣ m := fun x hx ↦
    dvd_trans (List.dvd_prod hx) ⟨2, by dsimp [m]; ring⟩
  have hsup : diagSpan M.snfChain M.snfChain_length_le ⊔
      (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) = diagSpan M.snfChain M.snfChain_length_le := by
    ext v; rw [mem_diagSpan_sup_smul_top_iff, mem_diagSpan_iff]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j hj ↦ by omega⟩, fun ⟨h1, _⟩ j ↦ ?_⟩
    · have hj := h (Fin.castLE M.snfChain_length_le i)
      simp only [Fin.val_castLE, i.isLt, ↓reduceDIte] at hj
      have hj' : (Nat.gcd m M.snfChain[i] : ℤ) ∣ v (Fin.castLE M.snfChain_length_le i) := by
        simpa [Fin.val_castLE] using hj
      rwa [show Nat.gcd m M.snfChain[i] = M.snfChain[i] from
        Nat.gcd_eq_right (hdvd _ (List.getElem_mem i.isLt))] at hj'
    · have hj : (j : ℕ) < M.snfChain.length := by omega
      simp only [hj, ↓reduceDIte]
      rw [show Nat.gcd m M.snfChain[j] = M.snfChain[j] from
        Nat.gcd_eq_right (hdvd _ (List.getElem_mem hj))]
      exact h1 ⟨j.val, hj⟩
  obtain ⟨γ, hγ⟩ := M.exists_glInt_map_eq_snfSpan
  have hmap : M.map (linearEquivOfGL γ).toLinearMap =
      diagSpan M.snfChain M.snfChain_length_le ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
    rw [hsup, linearEquivOfGL_toLinearMap]; exact hγ
  have hcongr := @AddCommGroup.invariantFactors_congr _ _ _ _
    AddSubgroup.finite_quotient_of_finiteIndex
    (finite_quotient_diagSpan_sup_smul M.snfChain_length_le (by omega : 0 < m))
    (Submodule.Quotient.equiv _ _ (linearEquivOfGL γ) hmap).toAddEquiv
  change AddCommGroup.invariantFactors ((Fin n → ℤ) ⧸ M.toAddSubgroup) = _ at hcongr
  rw [hcongr, invariantFactors_quotient_diagSpan_sup_smul M.snfChain_length_le hpos
    M.isChain_dvd_snfChain hm hdvd, hlen, Nat.sub_self, List.replicate_zero, List.append_nil]

/-- The index of a finite-index `ℤ`-submodule `M ≤ (Fin n → ℤ)` equals the product of the entries
of `M.snfChain`. -/
theorem index_eq_prod_snfChain {n : ℕ} (M : Submodule ℤ (Fin n → ℤ))
    [M.toAddSubgroup.FiniteIndex] : M.toAddSubgroup.index = M.snfChain.prod := by
  rw [AddSubgroup.index_eq_card, ← AddCommGroup.prod_invariantFactors,
    invariantFactors_quotient_of_snfChain]
  exact prod_filter_one_lt_eq_prod (fun _ hx ↦ M.pos_of_mem_snfChain hx)

/-- Two finite-index `ℤ`-submodules of `Fin n → ℤ` have isomorphic quotients if and only if they
lie in the same `GL_n(ℤ)`-orbit. -/
theorem nonempty_quotient_addEquiv_iff_exists_glInt_map_eq {n : ℕ}
    {M N : Submodule ℤ (Fin n → ℤ)}
    [M.toAddSubgroup.FiniteIndex] [N.toAddSubgroup.FiniteIndex] :
    Nonempty (((Fin n → ℤ) ⧸ M.toAddSubgroup) ≃+ ((Fin n → ℤ) ⧸ N.toAddSubgroup)) ↔
      ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
        M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = N := by
  rw [← snfChain_eq_iff_exists_glInt_map_eq,
    AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq,
    invariantFactors_quotient_of_snfChain, invariantFactors_quotient_of_snfChain]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [pos_dvd_chain_eq_replicate_append_filter (fun _ hx ↦ M.pos_of_mem_snfChain hx)
      M.isChain_dvd_snfChain,
    pos_dvd_chain_eq_replicate_append_filter (fun _ hx ↦ N.pos_of_mem_snfChain hx)
      N.isChain_dvd_snfChain,
    M.snfChain_length_eq_of_finiteIndex, N.snfChain_length_eq_of_finiteIndex, h]

/-- A finite abelian group `G` is isomorphic to a quotient `(Fin n → ℤ) ⧸ M` if and only if its
minimum number of generators `AddGroup.rank G` is at most `n`. -/
theorem exists_quotient_addEquiv_iff_rank_le {n : ℕ} {G : Type*} [AddCommGroup G] [Finite G] :
    (∃ M : Submodule ℤ (Fin n → ℤ), Nonempty (((Fin n → ℤ) ⧸ M.toAddSubgroup) ≃+ G)) ↔
      AddGroup.rank G ≤ n := by
  rw [AddCommGroup.rank_eq_length_invariantFactors]
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    have : Finite ((Fin n → ℤ) ⧸ M.toAddSubgroup) := Finite.of_equiv _ e.symm.toEquiv
    have : M.toAddSubgroup.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
    rw [← AddCommGroup.invariantFactors_congr e, invariantFactors_quotient_of_snfChain]
    exact le_trans (List.length_filter_le _ _) M.snfChain_length_le
  · intro hle
    let c := AddCommGroup.invariantFactors G
    have hcle : c.length ≤ n := hle
    let d := List.replicate (n - c.length) 1 ++ c
    have hd_len : d.length = n := by
      simp only [d, List.length_append, List.length_replicate]; omega
    have hpos_d : ∀ x ∈ d, 0 < x := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.mem_replicate] at hx; omega
      · exact (AddCommGroup.isInvariantFactorChain_invariantFactors G).pos hx
    have hch_d : d.IsChain (· ∣ ·) := List.IsChain.append
      (List.isChain_replicate_of_rel _ (dvd_refl 1))
      ((AddCommGroup.isInvariantFactorChain_iff.mp
        (AddCommGroup.isInvariantFactorChain_invariantFactors G)).2)
      fun x hx _ _ ↦ by rw [(List.mem_replicate.mp (List.mem_of_getLast? hx)).2]; exact one_dvd _
    let M : Submodule ℤ (Fin n → ℤ) := diagSpan d (by omega)
    have hsnf : M.snfChain = d := by
      rw [snfChain_eq_iff]; refine ⟨hpos_d, hch_d, by omega, 1, ?_⟩; simp [M, diagSpan, basisVec]
    have : M.toAddSubgroup.FiniteIndex := by rw [finiteIndex_iff_snfChain_length_eq, hsnf, hd_len]
    refine ⟨M, ?_⟩
    rw [AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq,
      invariantFactors_quotient_of_snfChain, hsnf]
    have hrep : (List.replicate (n - c.length) 1).filter (1 < ·) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by rw [List.mem_replicate] at hx; simp [hx.2]
    have hc : c.filter (1 < ·) = c := List.filter_eq_self.mpr fun x hx ↦ by
      simpa using (AddCommGroup.isInvariantFactorChain_invariantFactors G).one_lt hx
    change (List.replicate (n - c.length) 1 ++ c).filter (1 < ·) = c
    rw [List.filter_append, hrep, hc, List.nil_append]

private lemma diagSpan_replicate_eq_smul_top {n m : ℕ} {d : List ℕ} (hd : d.length ≤ n)
    (hlen : d.length = n) (hrep : d = List.replicate n m) :
    diagSpan d hd = (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
  ext v; rw [mem_diagSpan_iff, mem_zsmul_top_iff]
  exact ⟨fun ⟨h1, _⟩ j ↦ by simpa [hrep] using h1 ⟨j.val, by omega⟩,
    fun h ↦ ⟨fun i ↦ by simpa [hrep] using h (Fin.castLE hd i), fun j hj ↦ by omega⟩⟩

private lemma glInt_invariant_entry_eq {n : ℕ} (M : Submodule ℤ (Fin n → ℤ))
    (hinv : ∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
      M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = M)
    (hn : 0 < n) (hlen : M.snfChain.length = n) (j : ℕ) (hj : j < M.snfChain.length) :
    M.snfChain[j] = M.snfChain[0]'(by omega) := by
  obtain ⟨γ₀, hγ₀⟩ := M.exists_glInt_map_eq_snfSpan
  have hM_eq : M = diagSpan M.snfChain M.snfChain_length_le := (hinv γ₀).symm.trans hγ₀
  let i₀ : Fin n := ⟨0, hn⟩; let j₀ : Fin n := ⟨j, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ j₀
  let eσ : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ σ
  have hswap : ∀ a b : Fin n,
      ((M.snfChain[a.val]'(by omega) : ℤ) • basisVec b) ∈ diagSpan M.snfChain M.snfChain_length_le →
      (M.snfChain[b.val]'(by omega)) ∣ (M.snfChain[a.val]'(by omega)) := fun a b hm ↦ by
    have h1 := (mem_diagSpan_iff M.snfChain_length_le _).mp hm |>.1 ⟨b.val, by omega⟩
    rw [show Fin.castLE M.snfChain_length_le ⟨b.val, by omega⟩ = b from Fin.ext rfl] at h1
    simpa [Int.ofNat_dvd] using h1
  have hmem_eσ : ∀ v, v ∈ M → eσ v ∈ M := fun v hv ↦ by
    rw [← hinv (glOfLinearEquiv eσ), glOfLinearEquiv_mulVecLin]; exact ⟨v, hv, rfl⟩
  have hmap_single : ∀ k : Fin n, eσ (basisVec k) = basisVec (σ k) := fun k ↦ by
    ext l; simp only [eσ, LinearEquiv.funCongrLeft_apply, basisVec_apply]
    simp [show σ l = k ↔ l = σ k from
      ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩]
  have hMmem : ∀ v, v ∈ M ↔ v ∈ diagSpan M.snfChain M.snfChain_length_le := fun v ↦ by
    have heq : M = diagSpan M.snfChain M.snfChain_length_le := hM_eq
    exact ⟨fun hv ↦ heq ▸ hv, fun hv ↦ heq.symm ▸ hv⟩
  have hdvd₁ : M.snfChain[j] ∣ M.snfChain[0]'(by omega) := by
    have h1 := hmem_eσ _ ((hMmem _).mpr (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
    rw [map_smul, hmap_single, show Fin.castLE M.snfChain_length_le ⟨0, by omega⟩ = i₀ from
      Fin.ext rfl, Equiv.swap_apply_left, hMmem] at h1
    exact hswap i₀ j₀ h1
  have hdvd₂ : M.snfChain[0]'(by omega) ∣ M.snfChain[j] := by
    have h2 := hmem_eσ _ ((hMmem _).mpr (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩))
    rw [map_smul, hmap_single, show Fin.castLE M.snfChain_length_le ⟨j, hj⟩ = j₀ from
      Fin.ext rfl, Equiv.swap_apply_right, hMmem] at h2
    exact hswap j₀ i₀ h2
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-- A finite-index `ℤ`-submodule `M ≤ (Fin n → ℤ)` is `GL_n(ℤ)`-invariant if and only if its Smith
normal form chain is constant `[m, ..., m]` for some `m > 0`. -/
theorem finiteIndex_glInt_invariant_iff_snfChain_eq_replicate {n : ℕ}
    (M : Submodule ℤ (Fin n → ℤ)) [M.toAddSubgroup.FiniteIndex] :
    (∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
        M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = M) ↔
      ∃ m : ℕ, 0 < m ∧ M.snfChain = List.replicate n m := by
  have hlen : M.snfChain.length = n := M.snfChain_length_eq_of_finiteIndex
  constructor
  · intro hinv; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, Nat.one_pos, List.eq_nil_of_length_eq_zero hlen⟩
    · refine ⟨M.snfChain[0]'(by omega), M.pos_of_mem_snfChain (List.getElem_mem (by omega)),
        List.ext_getElem (by simp [hlen]) fun j hj₁ _ ↦ ?_⟩
      simpa only [List.getElem_replicate] using glInt_invariant_entry_eq M hinv hn hlen j hj₁
  · rintro ⟨m, _, hrep⟩ γ
    obtain ⟨γ₀, hγ₀⟩ := M.exists_glInt_map_eq_snfSpan
    have hM_eq : M = (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
      have h1 : M.map (linearEquivOfGL γ₀).toLinearMap =
          (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
        rw [linearEquivOfGL_toLinearMap, ← diagSpan_replicate_eq_smul_top M.snfChain_length_le hlen
          hrep]; exact hγ₀
      have h2 := congrArg (Submodule.map (linearEquivOfGL γ₀).symm.toLinearMap) h1
      simpa [← Submodule.map_comp, map_zsmul_top] using h2
    rw [hM_eq, ← linearEquivOfGL_toLinearMap, map_zsmul_top]

/-- A finite-index `ℤ`-submodule `M ≤ (Fin n → ℤ)` is `GL_n(ℤ)`-invariant if and only if
`M = (m : ℤ) • ⊤` for some positive integer `m`. -/
theorem finiteIndex_glInt_invariant_iff_eq_smul_top {n : ℕ}
    (M : Submodule ℤ (Fin n → ℤ)) [M.toAddSubgroup.FiniteIndex] :
    (∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
        M.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = M) ↔
      ∃ m : ℕ, 0 < m ∧ M = (m : ℤ) • ⊤ := by
  constructor
  · intro hinv
    obtain ⟨m, hm, hrep⟩ := (M.finiteIndex_glInt_invariant_iff_snfChain_eq_replicate).mp hinv
    obtain ⟨γ₀, hγ₀⟩ := M.exists_glInt_map_eq_snfSpan
    exact ⟨m, hm, ((hinv γ₀).symm.trans hγ₀).trans (diagSpan_replicate_eq_smul_top
      M.snfChain_length_le M.snfChain_length_eq_of_finiteIndex hrep)⟩
  · rintro ⟨m, _, rfl⟩ γ; rw [← linearEquivOfGL_toLinearMap, map_zsmul_top]

/-! ### Finiteness, index-`m` orbit classification, and prime-index counting -/

private lemma zsmul_top_le_of_index_eq {n m : ℕ} {M : Submodule ℤ (Fin n → ℤ)}
    (hidx : M.toAddSubgroup.index = m) : (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) ≤ M := by
  intro v hv; rw [mem_zsmul_top_iff] at hv; choose w hw using hv
  rw [show v = m • w by ext j; simp [hw j]]
  refine (QuotientAddGroup.eq_zero_iff (N := M.toAddSubgroup) (m • w)).mp ?_
  rw [QuotientAddGroup.mk_nsmul, ← hidx, AddSubgroup.index_eq_card]
  rcases addOrderOf_dvd_natCard (QuotientAddGroup.mk (s := M.toAddSubgroup) w) with ⟨k, hk⟩
  rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]

/-- There are only finitely many `ℤ`-submodules of `Fin n → ℤ` of a given positive index `m`. -/
theorem finite_finiteIndex_of_index_eq {n m : ℕ} (hm : 0 < m) :
    Finite { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = m } := by
  have : NeZero m := ⟨hm.ne'⟩
  let π : (Fin n → ℤ) →+ (Fin n → ZMod m) :=
    { toFun := fun v j ↦ (v j : ZMod m), map_zero' := by ext j; simp
      map_add' := fun _ _ ↦ by ext j; simp }
  refine Finite.of_injective (fun M : { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = m }
      ↦ π '' (M.val : Set (Fin n → ℤ))) ?_
  rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ heq; apply Subtype.ext
  have hsub : ∀ A B : Submodule ℤ (Fin n → ℤ),
      B.toAddSubgroup.index = m → π '' (A : Set (Fin n → ℤ)) = π '' (B : Set (Fin n → ℤ)) →
      A ≤ B := fun A B hB hab x hx ↦ by
    rcases hab ▸ Set.mem_image_of_mem π hx with ⟨y, hy, hyx⟩
    have hdiff : x - y ∈ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
      rw [mem_zsmul_top_iff]; intro j; refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
      have := congrFun hyx j; simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
      rw [Pi.sub_apply, Int.cast_sub, this, sub_self]
    simpa using B.add_mem (zsmul_top_le_of_index_eq hB hdiff) hy
  exact le_antisymm (hsub M₁ M₂ h₂ heq) (hsub M₂ M₁ h₁ heq.symm)

/-- A list `d : List ℕ` arises as `M.snfChain` for a submodule `M ≤ (Fin n → ℤ)` of positive
index `m` if and only if `d` is a positive divisibility chain of length `n` and product `m`. -/
theorem snfChain_mem_iff_of_index_eq {n m : ℕ} (hm : 0 < m) (d : List ℕ) :
    (∃ M : Submodule ℤ (Fin n → ℤ), M.toAddSubgroup.index = m ∧ M.snfChain = d) ↔
      (∀ x ∈ d, 0 < x) ∧ d.IsChain (· ∣ ·) ∧ d.length = n ∧ d.prod = m := by
  constructor
  · rintro ⟨M, hidx, rfl⟩
    have : M.toAddSubgroup.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr (by omega)
    exact ⟨fun _ hx ↦ M.pos_of_mem_snfChain hx, M.isChain_dvd_snfChain,
      M.snfChain_length_eq_of_finiteIndex, by rw [← M.index_eq_prod_snfChain, hidx]⟩
  · rintro ⟨hpos, hch, hlen, hprod⟩
    let M : Submodule ℤ (Fin n → ℤ) := diagSpan d (by omega)
    have hsnf : M.snfChain = d := by
      rw [snfChain_eq_iff]; refine ⟨hpos, hch, by omega, 1, ?_⟩; simp [M, diagSpan, basisVec]
    have : M.toAddSubgroup.FiniteIndex := by rw [finiteIndex_iff_snfChain_length_eq, hsnf, hlen]
    exact ⟨M, by rw [M.index_eq_prod_snfChain, hsnf, hprod], hsnf⟩

/-- Bijection between length-`n` positive divisibility chains of product `m` and invariant-factor
chains (entries `> 1`) of length at most `n` and product `m`. -/
def snfChainEquivInvariantFactorChain (n m : ℕ) :
    { d : List ℕ // (∀ x ∈ d, 0 < x) ∧ d.IsChain (· ∣ ·) ∧ d.length = n ∧ d.prod = m } ≃
      { c : List ℕ // AddCommGroup.IsInvariantFactorChain c ∧ c.length ≤ n ∧ c.prod = m } where
  toFun d :=
    ⟨d.val.filter (1 < ·), isInvariantFactorChain_filter_one_lt d.property.1 d.property.2.1,
      le_trans (List.length_filter_le _ _) (le_of_eq d.property.2.2.1),
      by rw [prod_filter_one_lt_eq_prod d.property.1, d.property.2.2.2]⟩
  invFun c :=
    ⟨List.replicate (n - c.val.length) 1 ++ c.val,
      fun x hx ↦ by
        rcases List.mem_append.mp hx with hx | hx
        · rw [List.mem_replicate] at hx; omega
        · exact c.property.1.pos hx,
      List.IsChain.append (List.isChain_replicate_of_rel _ (dvd_refl 1))
        ((AddCommGroup.isInvariantFactorChain_iff.mp c.property.1).2)
        fun x hx _ _ ↦ by rw [(List.mem_replicate.mp (List.mem_of_getLast? hx)).2]; exact one_dvd _,
      by simp [c.property.2.1], by simp [c.property.2.2]⟩
  left_inv d := Subtype.ext (by
    rcases d with ⟨l, hpos, hch, hlen, _⟩; dsimp only; rw [← hlen]
    exact (pos_dvd_chain_eq_replicate_append_filter hpos hch).symm)
  right_inv c := Subtype.ext (by
    dsimp only; rw [List.filter_append]
    have hrep : (List.replicate (n - c.val.length) 1).filter (1 < ·) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by rw [List.mem_replicate] at hx; simp [hx.2]
    have hc : c.val.filter (1 < ·) = c.val :=
      List.filter_eq_self.mpr fun x hx ↦ by simpa using c.property.1.one_lt hx
    simp [hrep, hc])

@[simp]
theorem snfChainEquivInvariantFactorChain_apply (n m : ℕ)
    (d : { d : List ℕ // (∀ x ∈ d, 0 < x) ∧ d.IsChain (· ∣ ·) ∧ d.length = n ∧ d.prod = m }) :
    (snfChainEquivInvariantFactorChain n m d).val = d.val.filter (1 < ·) := by rfl

@[simp]
theorem snfChainEquivInvariantFactorChain_symm_apply (n m : ℕ)
    (c : { c : List ℕ // AddCommGroup.IsInvariantFactorChain c ∧ c.length ≤ n ∧ c.prod = m }) :
    ((snfChainEquivInvariantFactorChain n m).symm c).val =
      List.replicate (n - c.val.length) 1 ++ c.val := by rfl

/-- The `GL_n(ℤ)`-orbit equivalence relation on `ℤ`-submodules of `Fin n → ℤ` of index `m`. -/
def glIntOrbitSetoid (n m : ℕ) :
    Setoid { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = m } where
  r M N := ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
    M.val.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = N.val
  iseqv :=
    { refl := fun M ↦ ⟨1, by simp⟩
      symm := fun {M N} ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, by
        rw [← hγ, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
          ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.mulVecLin_one, Submodule.map_id]⟩
      trans := fun {M N P} ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦ ⟨γ₂ * γ₁, by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVecLin_mul, Submodule.map_comp, h₁, h₂]⟩ }

@[simp]
theorem glIntOrbitSetoid_iff {n m : ℕ}
    {M N : { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = m }} :
    (glIntOrbitSetoid n m).r M N ↔
      ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
        M.val.map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = N.val := by rfl

/-- Explicit bijection between `GL_n(ℤ)`-orbits of index-`m` sublattices of `Fin n → ℤ` and
invariant-factor chains of length at most `n` and product `m` (equivalently, isomorphism classes
of finite abelian groups of order `m` generated by at most `n` elements). -/
noncomputable def glIntOrbitQuotientEquivInvariantFactorChain (n m : ℕ) (hm : 0 < m) :
    _root_.Quotient (glIntOrbitSetoid n m) ≃
      { c : List ℕ // AddCommGroup.IsInvariantFactorChain c ∧ c.length ≤ n ∧ c.prod = m } :=
  let toSnf : _root_.Quotient (glIntOrbitSetoid n m) →
      { d : List ℕ // (∀ x ∈ d, 0 < x) ∧ d.IsChain (· ∣ ·) ∧ d.length = n ∧ d.prod = m } :=
    _root_.Quotient.lift
      (fun M ↦
        have : M.val.toAddSubgroup.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr (by omega)
        ⟨M.val.snfChain, fun _ hx ↦ M.val.pos_of_mem_snfChain hx, M.val.isChain_dvd_snfChain,
          M.val.snfChain_length_eq_of_finiteIndex, by rw [← M.val.index_eq_prod_snfChain,
              M.property]⟩)
      (fun _ _ h ↦ Subtype.ext (snfChain_eq_iff_exists_glInt_map_eq.mpr
        (glIntOrbitSetoid_iff.mp h)))
  (Equiv.ofBijective toSnf
    ⟨fun q₁ q₂ hq ↦ _root_.Quotient.inductionOn₂ q₁ q₂
      (fun _ _ h ↦ _root_.Quotient.sound (glIntOrbitSetoid_iff.mpr
        (snfChain_eq_iff_exists_glInt_map_eq.mp (congrArg Subtype.val h)))) hq,
     by rintro ⟨d, hpos, hch, hlen, hprod⟩
        obtain ⟨M, hidx, hsnf⟩ := (snfChain_mem_iff_of_index_eq hm d).mpr ⟨hpos, hch, hlen, hprod⟩
        exact ⟨_root_.Quotient.mk (glIntOrbitSetoid n m) ⟨M, hidx⟩, Subtype.ext hsnf⟩⟩).trans
    (snfChainEquivInvariantFactorChain n m)

@[simp]
theorem glIntOrbitQuotientEquivInvariantFactorChain_mk (n m : ℕ) (hm : 0 < m)
    (M : { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = m }) :
    (glIntOrbitQuotientEquivInvariantFactorChain n m hm
      (_root_.Quotient.mk (glIntOrbitSetoid n m) M)).val = M.val.snfChain.filter (1 < ·) := by rfl

/-! ### Prime-index sublattice count -/

private def primeFunctionalKernel {n p : ℕ} (v : Fin n → ZMod p) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker
    ({ toFun := fun x ↦ ∑ i : Fin n, (x i : ZMod p) * v i
       map_add' := fun _ _ ↦ by simp only [Pi.add_apply, Int.cast_add, add_mul,
         Finset.sum_add_distrib]
       map_smul' := fun c x ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul]
         rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring } :
      (Fin n → ℤ) →ₗ[ℤ] ZMod p)

private lemma mem_primeFunctionalKernel_iff {n p : ℕ} (v : Fin n → ZMod p) (x : Fin n → ℤ) :
    x ∈ primeFunctionalKernel v ↔ ∑ i : Fin n, (x i : ZMod p) * v i = 0 := Iff.rfl

private lemma index_primeFunctionalKernel {n p : ℕ} (hp : p.Prime)
    {v : Fin n → ZMod p} (hv : v ≠ 0) : (primeFunctionalKernel v).toAddSubgroup.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : (Fin n → ℤ) →+ ZMod p :=
    { toFun := fun x ↦ ∑ i : Fin n, (x i : ZMod p) * v i
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (y * (v i₀)⁻¹)
    refine ⟨z • basisVec i₀, ?_⟩
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul, basisVec_apply]
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp only [↓reduceIte, mul_one, hz, mul_assoc]; rw [inv_mul_cancel₀ hi₀, mul_one]
  have hker : φ.ker = (primeFunctionalKernel v).toAddSubgroup := by
    ext x; rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup,
      mem_primeFunctionalKernel_iff]; rfl
  have eqv := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  rw [AddSubgroup.index_eq_card, Nat.card_congr eqv.toEquiv, Nat.card_zmod]

private lemma primeFunctionalKernel_eq_iff {n p : ℕ} (hp : p.Prime)
    {v w : Fin n → ZMod p} (hv : v ≠ 0) (hw : w ≠ 0) :
    primeFunctionalKernel v = primeFunctionalKernel w ↔ ∃ c : (ZMod p)ˣ, w = (c : ZMod p) • v := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro heq; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hdot : ∀ y : Fin n → ZMod p,
        (∑ i : Fin n, y i * v i = 0) ↔ (∑ i : Fin n, y i * w i = 0) := fun y ↦ by
      choose x hx using fun i ↦ ZMod.intCast_surjective (y i)
      simpa [hx, mem_primeFunctionalKernel_iff] using show x ∈ primeFunctionalKernel v ↔
        x ∈ primeFunctionalKernel w by rw [heq]
    let c₀ : ZMod p := w i₀ * (v i₀)⁻¹
    have hw_eq : ∀ j : Fin n, w j = c₀ * v j := fun j ↦ by
      let y : Fin n → ZMod p := fun k ↦ (if k = i₀ then v j else 0) - (if k = j then v i₀ else 0)
      have hyv : ∑ i : Fin n, y i * v i = 0 := by
        simp only [y, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]; ring
      have hcalc : v j * w i₀ - v i₀ * w j = 0 := by
        simpa [y, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] using (hdot y).mp hyv
      have hmul : v i₀ * w j = w i₀ * v j := by
        have h1 := (sub_eq_zero.mp hcalc).symm; rwa [mul_comm (v j)] at h1
      calc w j = (v i₀)⁻¹ * (v i₀ * w j) := by rw [← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
        _ = (v i₀)⁻¹ * (w i₀ * v j) := by rw [hmul]
        _ = c₀ * v j := by dsimp [c₀]; ring
    exact ⟨Units.mk0 c₀ fun h0 ↦ hw (by ext j; simp [hw_eq j, h0]), funext hw_eq⟩
  · rintro ⟨c, rfl⟩; ext x; rw [mem_primeFunctionalKernel_iff, mem_primeFunctionalKernel_iff]
    have hsum : (∑ i : Fin n, (x i : ZMod p) * ((c : ZMod p) • v) i) =
        (c : ZMod p) * ∑ i : Fin n, (x i : ZMod p) * v i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, mul_eq_zero, or_iff_right c.ne_zero]

private lemma exists_primeFunctionalKernel_of_index_eq_prime {n p : ℕ} (hp : p.Prime)
    {M : Submodule ℤ (Fin n → ℤ)} (hidx : M.toAddSubgroup.index = p) :
    ∃ v : Fin n → ZMod p, v ≠ 0 ∧ M = primeFunctionalKernel v := by
  have : Fact p.Prime := ⟨hp⟩
  have : M.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (by rw [hidx]; exact hp.ne_zero)
  have hcard : Nat.card ((Fin n → ℤ) ⧸ M.toAddSubgroup) = p := by
    rw [← AddSubgroup.index_eq_card, hidx]
  have : Nontrivial ((Fin n → ℤ) ⧸ M.toAddSubgroup) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  have : IsAddCyclic ((Fin n → ℤ) ⧸ M.toAddSubgroup) := isAddCyclic_of_prime_card hcard
  have hinv : AddCommGroup.invariantFactors ((Fin n → ℤ) ⧸ M.toAddSubgroup) = [p] := by
    rw [AddCommGroup.invariantFactors_eq_singleton_card_of_isAddCyclic, hcard]
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq.mpr
    (hinv.trans (AddCommGroup.invariantFactors_zmod hp.one_lt).symm)
  let ψ : (Fin n → ℤ) →+ ZMod p := e.toAddMonoidHom.comp (QuotientAddGroup.mk' M.toAddSubgroup)
  let v : Fin n → ZMod p := fun i ↦ ψ (basisVec i)
  have hψ : ∀ x : Fin n → ℤ, ψ x = ∑ i : Fin n, (x i : ZMod p) * v i := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • basisVec i := by ext j; simp [Finset.sum_apply]
    conv_lhs => rw [hx]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, zsmul_eq_mul]
  have hv : v ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := (e.surjective.comp (QuotientAddGroup.mk'_surjective M.toAddSubgroup)) 1
    change ψ x = 1 at hx; rw [hψ x, h0] at hx; simp at hx
  refine ⟨v, hv, ?_⟩
  ext x; rw [← Submodule.mem_toAddSubgroup (p := M), ← QuotientAddGroup.eq_zero_iff,
    mem_primeFunctionalKernel_iff, ← hψ x]
  simp [ψ, map_eq_zero_iff _ e.injective]

/-- The number of `ℤ`-submodules of `Fin n → ℤ` of prime index `p` equals `∑ i < n, p ^ i`. -/
theorem card_index_prime_eq_geomSum {n p : ℕ} (hp : p.Prime) :
    Nat.card { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p } =
      ∑ i : Fin n, p ^ (i : ℕ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p } :=
    finite_finiteIndex_of_index_eq hp.pos
  let _ : Fintype { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p } := Fintype.ofFinite _
  let f : { v : Fin n → ZMod p // v ≠ 0 } →
      { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p } :=
    fun v ↦ ⟨primeFunctionalKernel v.val, index_primeFunctionalKernel hp v.property⟩
  have hfiber : ∀ M : { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p },
      (Finset.univ.filter fun v : { v : Fin n → ZMod p // v ≠ 0 } ↦ f v = M).card = p - 1 := by
    rintro ⟨M, hidx⟩
    obtain ⟨v₀, hv₀, rfl⟩ := exists_primeFunctionalKernel_of_index_eq_prime hp hidx
    rw [← (by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] : Fintype.card (ZMod p)ˣ =
      p - 1)]
    symm
    refine Finset.card_bij (fun (c : (ZMod p)ˣ) _ ↦ (⟨(c : ZMod p) • v₀, fun h0 ↦ hv₀ (by
        ext i; exact (mul_eq_zero.mp (congrFun h0 i)).resolve_left c.ne_zero)⟩ :
        { v : Fin n → ZMod p // v ≠ 0 })) ?_ ?_ ?_
    · intro c _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Subtype.mk.injEq]
      refine (primeFunctionalKernel_eq_iff hp ?_ hv₀).mpr ⟨c⁻¹, ?_⟩
      · intro h0; apply hv₀; ext i; exact (mul_eq_zero.mp (congrFun h0 i)).resolve_left c.ne_zero
      · ext i; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    · intro c₁ _ c₂ _ heq; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀
      exact Units.ext (mul_right_cancel₀ hi₀ (congrFun (congrArg Subtype.val heq) i₀))
    · rintro ⟨v, hv⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Subtype.mk.injEq] at hmem
      obtain ⟨c, hc⟩ := (primeFunctionalKernel_eq_iff hp hv₀ hv).mp hmem.symm
      exact ⟨c, Finset.mem_univ _, Subtype.ext hc.symm⟩
  have hcount : Fintype.card { v : Fin n → ZMod p // v ≠ 0 } =
      Fintype.card { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p } * (p - 1) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]; simp [hfiber]
  have hcard_nz : Fintype.card { v : Fin n → ZMod p // v ≠ 0 } = p ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hgeom : (∑ i : Fin n, p ^ (i : ℕ)) * (p - 1) = p ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range]; exact geom_sum_mul_of_one_le hp.one_le n
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) (by rw [← hcount, hcard_nz,
    ← hgeom])

/-- The number of `ℤ`-submodules of `Fin n → ℤ` of prime index `p` equals `(p ^ n - 1) / (p - 1)`.
-/
theorem card_index_prime_eq_div {n p : ℕ} (hp : p.Prime) :
    Nat.card { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p } =
      (p ^ n - 1) / (p - 1) := by
  rw [card_index_prime_eq_geomSum hp]
  have hgeom : (∑ i : Fin n, p ^ (i : ℕ)) * (p - 1) = p ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range]; exact geom_sum_mul_of_one_le hp.one_le n
  rw [← hgeom, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

end Submodule
