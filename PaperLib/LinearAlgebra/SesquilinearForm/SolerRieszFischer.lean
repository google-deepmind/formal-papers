module

public import PaperLib.LinearAlgebra.SesquilinearForm.OrthomodularSpace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Data.Nat.Pairing
import PaperLib.LinearAlgebra.SesquilinearForm.HilbertForm

/-!
# Swap Isometry, Unilateral Shift, and Orthomodular Riesz–Fischer Theorem

Develops the infinite orthogonal reflection, unilateral shift, represented positive cone, and
Riesz–Fischer machinery for orthonormal sequences in orthomodular spaces `(K, H, h)` over an
associative division `*`-ring `K`.

## Main definitions

* `PaperLib.OrthomodularSpace.swapIsometry`: right `K`-linear `h`-isometry between `{x_n}⊥⊥` and
  `{y_n}⊥⊥` for mutually orthogonal sequences with equal diagonal self-pairings (`2 ≠ 0`).

## Main results

* `PaperLib.OrthomodularSpace.unilateralShift_const_pairing_eq_zero`: `CharZero K`, positive-cone
  laws on `P = {h z z | z ∈ {e_n}⊥⊥}`, and unilateral shift obstruction `h (e n) q = c → c = 0`.
* `PaperLib.OrthomodularSpace.exists_rieszFischer_of_cone_bounded`: orthomodular Riesz–Fischer
  theorem and `16`-bound for cone-bounded commuting self-adjoint sequences.
* `PaperLib.OrthomodularSpace.rieszFischer_tail_bound`: `16 * δ ^ 2` cone bound on finite-rank
  remainders of Riesz–Fischer reconstructions.
* `PaperLib.OrthomodularSpace.gram_schmidt_cone_bound`: orthomodular cone Cauchy–Schwarz bound
  `(r ^ 2 : ℚ) - star (h u₁ u₂) * h u₁ u₂ ∈ P` for `u₁, u₂ ∈ {e_n}⊥⊥` bounded in `P` by `r > 0`.

## References

* M. P. Solèr, *Characterization of Hilbert spaces by orthomodular spaces*, Commun. Algebra **23**
  (1995), 219–243, DOI `10.1080/00927879508825218`.
* A. Prestel, *On Solèr's characterization of Hilbert spaces*, Manuscripta Math. **86** (1995),
  225–238, DOI `10.1007/BF02567991`.
* S. S. Holland, Jr., *Orthomodularity in infinite dimensions: a theorem of M. Solèr*, Bull. Amer.
  Math. Soc. **32** (1995), 205–234, DOI `10.1090/S0273-0979-1995-00593-8`.
* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

public section

open MulOpposite Order Submodule TauCeti OrthomodularSpace
open scoped OrthomodularSpace

namespace PaperLib.OrthomodularSpace

universe u v

/-! ### Orthoclosure Helpers, Swap Isometry, and Unilateral Shift -/

section SwapAndShift

section RingHelpers
variable {K : Type u} {H : Type v} [Ring K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
  {h : StarHermitianForm K H} {han : IsAnisotropic h}

private lemma mem_closure_compl_iff {S : Set H} {x : H} :
    x ∈ (ClosedSubspace.closure h han S)ᶜ ↔ ∀ y ∈ S, h x y = 0 := by
  change x ∈ perpSubmodule h (perpSubmodule h (perpSubmodule h S : Set H) : Set H) ↔ _
  rw [perpSubmodule_perpSubmodule_perpSubmodule, mem_perpSubmodule_iff]

private lemma closure_le_compl_closure_iff {S T : Set H} :
    ClosedSubspace.closure h han S ≤ (ClosedSubspace.closure h han T)ᶜ ↔
      ∀ s ∈ S, ∀ t ∈ T, h s t = 0 := by
  rw [ClosedSubspace.closure_le_iff]
  exact ⟨fun H0 s hs ↦ mem_closure_compl_iff.mp (H0 hs),
    fun H0 s hs ↦ mem_closure_compl_iff.mpr (H0 s hs)⟩

private lemma eq_of_mem_closure_of_forall_eq {S : Set H} {u v : H}
    (hu : u ∈ ClosedSubspace.closure h han S) (hv : v ∈ ClosedSubspace.closure h han S)
    (heq : ∀ s ∈ S, h s u = h s v) : u = v := by
  let M := ClosedSubspace.closure h han S
  have hMc : u - v ∈ Mᶜ := mem_closure_compl_iff.mpr fun s hs ↦
    (apply_eq_zero_comm h).mp (by rw [h.sub_right, heq s hs, sub_self])
  exact sub_eq_zero.mp (han (u - v) (hMc (u - v) (M.toSubmodule.sub_mem hu hv)))

end RingHelpers

private lemma star_mul_self_eq_zero_iff {K : Type u} [DivisionRing K] [StarRing K] {a : K} :
    star a * a = 0 ↔ a = 0 := by rw [mul_eq_zero, star_eq_zero, or_self]

/-- **Swap isometry**: given two sequences `x, y : ℕ → H` of nonzero pairwise orthogonal vectors in
an orthomodular space `(K, H, h)` (`(2 : K) ≠ 0`) that are mutually orthogonal and satisfy
`h (x n) (x n) = h (y n) (y n)` for all `n`, constructs a right `K`-linear `h`-isometry between
`(ClosedSubspace.closure h hom.isAnisotropic (Set.range x)).toSubmodule` and
`(ClosedSubspace.closure h hom.isAnisotropic (Set.range y)).toSubmodule` sending `x n ↦ y n`. -/
noncomputable def swapIsometry {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (h2 : (2 : K) ≠ 0)
    (x y : ℕ → H) (hx_ne : ∀ n, x n ≠ 0) (hy_ne : ∀ n, y n ≠ 0)
    (hx_orth : Pairwise fun m n ↦ h (x m) (x n) = 0)
    (hy_orth : Pairwise fun m n ↦ h (y m) (y n) = 0)
    (hxy_orth : ∀ m n, h (x m) (y n) = 0) (heq : ∀ n, h (x n) (x n) = h (y n) (y n)) :
    { Ψ : (ClosedSubspace.closure h hom.isAnisotropic (Set.range x)).toSubmodule ≃ₗ[Kᵐᵒᵖ]
          (ClosedSubspace.closure h hom.isAnisotropic (Set.range y)).toSubmodule //
      (∀ u v, h (Ψ u).val (Ψ v).val = h u.val v.val) ∧
      ∀ n, (Ψ ⟨x n, ClosedSubspace.subset_closure (Set.range x) ⟨n, rfl⟩⟩).val = y n } := by
  let han := hom.isAnisotropic; let _ := hom.toCompleteOrthomodularLattice
  let Dpos := ClosedSubspace.closure h han (Set.range fun n ↦ x n + y n)
  let Dneg := ClosedSubspace.closure h han (Set.range fun n ↦ x n - y n)
  let V := Dpos ⊔ Dneg; let X := ClosedSubspace.closure h han (Set.range x)
  let Y := ClosedSubspace.closure h han (Set.range y)
  have hyx : ∀ m n, h (y m) (x n) = 0 := fun m n ↦ (apply_eq_zero_comm h).mp (hxy_orth n m)
  have hDneg_le : Dneg ≤ Dposᶜ := closure_le_compl_closure_iff.mpr <| by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    rw [h.sub_left, h.add_right, h.add_right, hxy_orth n m, hyx n m, add_zero, zero_add]
    by_cases hnm : n = m; · subst hnm; rw [heq n, sub_self]
    · rw [hx_orth hnm, hy_orth hnm, sub_zero]
  have hDpos_le : Dpos ≤ Dnegᶜ := Ortholattice.le_compl_iff_le_compl.mp hDneg_le
  have hV_inf : V ⊓ Dposᶜ = Dneg := by
    have h1 := ComplOrthomodularLattice.orthomodular hDneg_le
    rw [← Ortholattice.compl_sup Dpos Dneg] at h1
    exact (h1 ▸ ComplOrthomodularLattice.orthomodular_dual (le_sup_right : Dneg ≤ Dpos ⊔ Dneg)).symm
  have hdecomp : ∀ z ∈ V, hom.orthoProj Dpos z + hom.orthoProj Dneg z = z := fun z hz ↦ by
    have hrem : z - hom.orthoProj Dpos z ∈ Dneg := hV_inf ▸
      ⟨V.toSubmodule.sub_mem hz ((le_sup_left : Dpos ≤ V) (hom.orthoProj_mem Dpos z)),
        hom.sub_orthoProj_mem_compl Dpos z⟩
    have hneg_z : hom.orthoProj Dneg z = z - hom.orthoProj Dpos z := by
      conv_lhs => rw [← add_sub_cancel (hom.orthoProj Dpos z) z]
      rw [map_add, hom.orthoProj_apply_of_mem_compl Dneg (hDpos_le (hom.orthoProj_mem Dpos z)),
        zero_add, hom.orthoProj_apply_of_mem Dneg hrem]
    rw [hneg_z, add_sub_cancel]
  let R : H →ₗ[Kᵐᵒᵖ] H := hom.orthoProj Dpos - hom.orthoProj Dneg
  have hR_mem : ∀ z, R z ∈ V := fun z ↦
    V.toSubmodule.sub_mem ((le_sup_left : Dpos ≤ V) (hom.orthoProj_mem Dpos z))
      ((le_sup_right : Dneg ≤ V) (hom.orthoProj_mem Dneg z))
  have hR_inv : ∀ z ∈ V, R (R z) = z := fun z hz ↦ by
    change hom.orthoProj Dpos (hom.orthoProj Dpos z - hom.orthoProj Dneg z) -
      hom.orthoProj Dneg (hom.orthoProj Dpos z - hom.orthoProj Dneg z) = z
    rw [map_sub, map_sub, hom.orthoProj_idem, hom.orthoProj_idem,
      hom.orthoProj_apply_of_mem_compl Dpos (hDneg_le (hom.orthoProj_mem Dneg z)),
      hom.orthoProj_apply_of_mem_compl Dneg (hDpos_le (hom.orthoProj_mem Dpos z)),
      sub_zero, zero_sub, sub_neg_eq_add, hdecomp z hz]
  have hR_iso : ∀ z ∈ V, ∀ w ∈ V, h (R z) (R w) = h z w := fun z hz w hw ↦ by
    have ho1 := (hDpos_le (hom.orthoProj_mem Dpos z)) _ (hom.orthoProj_mem Dneg w)
    have ho2 := (hDneg_le (hom.orthoProj_mem Dneg z)) _ (hom.orthoProj_mem Dpos w)
    calc h (hom.orthoProj Dpos z - hom.orthoProj Dneg z)
          (hom.orthoProj Dpos w - hom.orthoProj Dneg w)
        = h (hom.orthoProj Dpos z) (hom.orthoProj Dpos w) +
            h (hom.orthoProj Dneg z) (hom.orthoProj Dneg w) := by
          rw [h.sub_left, h.sub_right, h.sub_right, ho1, ho2, sub_zero, zero_sub, sub_neg_eq_add]
      _ = h (hom.orthoProj Dpos z + hom.orthoProj Dneg z)
            (hom.orthoProj Dpos w + hom.orthoProj Dneg w) := by
          rw [h.add_left, h.add_right, h.add_right, ho1, ho2, add_zero, zero_add]
      _ = h z w := by rw [hdecomp z hz, hdecomp w hw]
  let half : K := (2 : K)⁻¹
  have hhalf : half + half = 1 := by
    rw [← one_mul half, ← add_mul, one_add_one_eq_two, mul_inv_cancel₀ h2]
  have hx_sp : ∀ n, op half • (x n + y n) + op half • (x n - y n) = x n := fun n ↦ by
    rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul, ← op_add, hhalf, op_one, one_smul]
  have hy_sp : ∀ n, op half • (x n + y n) - op half • (x n - y n) = y n := fun n ↦ by
    rw [smul_add, smul_sub, add_sub_sub_cancel, ← add_smul, ← op_add, hhalf, op_one, one_smul]
  have hpos_m : ∀ n, x n + y n ∈ Dpos := fun n ↦ ClosedSubspace.subset_closure _ ⟨n, rfl⟩
  have hneg_m : ∀ n, x n - y n ∈ Dneg := fun n ↦ ClosedSubspace.subset_closure _ ⟨n, rfl⟩
  have hx_V : ∀ n, x n ∈ V := fun n ↦ hx_sp n ▸ V.toSubmodule.add_mem
    (V.toSubmodule.smul_mem _ ((le_sup_left : Dpos ≤ V) (hpos_m n)))
    (V.toSubmodule.smul_mem _ ((le_sup_right : Dneg ≤ V) (hneg_m n)))
  have hy_V : ∀ n, y n ∈ V := fun n ↦ hy_sp n ▸ V.toSubmodule.sub_mem
    (V.toSubmodule.smul_mem _ ((le_sup_left : Dpos ≤ V) (hpos_m n)))
    (V.toSubmodule.smul_mem _ ((le_sup_right : Dneg ≤ V) (hneg_m n)))
  have hX_V : X ≤ V := ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact hx_V n)
  have hY_V : Y ≤ V := ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact hy_V n)
  have hRx : ∀ n, R (x n) = y n := fun n ↦ by
    have hp : R (x n + y n) = x n + y n := by
      change hom.orthoProj Dpos _ - hom.orthoProj Dneg _ = _
      rw [hom.orthoProj_apply_of_mem Dpos (hpos_m n),
        hom.orthoProj_apply_of_mem_compl Dneg (hDpos_le (hpos_m n)), sub_zero]
    have hn : R (x n - y n) = -(x n - y n) := by
      change hom.orthoProj Dpos _ - hom.orthoProj Dneg _ = _
      rw [hom.orthoProj_apply_of_mem_compl Dpos (hDneg_le (hneg_m n)),
        hom.orthoProj_apply_of_mem Dneg (hneg_m n), zero_sub]
    conv_lhs => rw [← hx_sp n]
    rw [map_add, map_smul, map_smul, hp, hn, smul_neg, ← sub_eq_add_neg, hy_sp]
  have hRy : ∀ n, R (y n) = x n := fun n ↦ by rw [← hRx n, hR_inv (x n) (hx_V n)]
  have hmap : ∀ (a b : ℕ → H), (∀ n, a n ∈ V) → (∀ n, b n ∈ V) → (∀ n, R (a n) = b n) →
      ∀ z ∈ ClosedSubspace.closure h han (Set.range a),
        R z ∈ ClosedSubspace.closure h han (Set.range b) :=
    fun a b haV hbV hRab z hz w hw ↦ by
      have hRw : R (hom.orthoProj V w) ∈ perpSubmodule h (Set.range a) := by
        rintro _ ⟨n, rfl⟩
        rw [← hR_iso _ (hR_mem _) _ (haV n), hR_inv _ (hom.orthoProj_mem V w), hRab n,
          hom.orthoProj_self_adjoint V w (b n), hom.orthoProj_apply_of_mem V (hbV n)]
        exact hw (b n) ⟨n, rfl⟩
      rw [← hom.orthoProj_apply_of_mem V (hR_mem z), hom.orthoProj_self_adjoint V (R z) w,
        ← hR_iso _ (hR_mem z) _ (hom.orthoProj_mem V w),
        hR_inv z (ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact haV n) hz)]
      exact hz (R (hom.orthoProj V w)) hRw
  let _ := hx_ne 0; let _ := hy_ne 0
  exact ⟨{
    toFun := fun u ↦ ⟨R u.val, hmap x y hx_V hy_V hRx u.val u.property⟩
    invFun := fun v ↦ ⟨R v.val, hmap y x hy_V hx_V hRy v.val v.property⟩
    left_inv := fun u ↦ Subtype.ext (hR_inv u.val (hX_V u.property))
    right_inv := fun v ↦ Subtype.ext (hR_inv v.val (hY_V v.property))
    map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add R u₁.val u₂.val)
    map_smul' := fun a u ↦ Subtype.ext (map_smul R a u.val)
  }, ⟨fun u v ↦ hR_iso u.val (hX_V u.property) v.val (hX_V v.property), hRx⟩⟩

private structure OrthonormalSeq {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) where
  e : ℕ → H
  orth : Pairwise fun i j ↦ h (e i) (e j) = 0
  one : ∀ i, h (e i) (e i) = 1

section OrthonormalCone
variable {K : Type u} {H : Type v} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
  {h : StarHermitianForm K H} {hom : IsOrthomodular h}

private abbrev OrthonormalSeq.space (s : OrthonormalSeq hom) :
    ClosedSubspace h hom.isAnisotropic :=
  ClosedSubspace.closure h hom.isAnisotropic (Set.range s.e)

private lemma OrthonormalSeq.mem (s : OrthonormalSeq hom) (n : ℕ) : s.e n ∈ s.space :=
  ClosedSubspace.subset_closure (Set.range s.e) ⟨n, rfl⟩

private abbrev OrthonormalSeq.cone (s : OrthonormalSeq hom) : Set K :=
  {a : K | ∃ z ∈ s.space, h z z = a}

private lemma OrthonormalSeq.ne_zero (s : OrthonormalSeq hom) (i : ℕ) : s.e i ≠ 0 :=
  fun h0 ↦ one_ne_zero (by rw [← s.one i, h0, h.zero_right])

private lemma OrthonormalSeq.charZero (s : OrthonormalSeq hom) : CharZero K := by
  refine ⟨fun m n hmn ↦ ?_⟩
  suffices hzero : ∀ k : ℕ, (k : K) = 0 → k = 0 by
    rcases le_total m n with hle | hle
    · have := hzero (n - m) (by rw [Nat.cast_sub hle, hmn, sub_self]); omega
    · have := hzero (m - n) (by rw [Nat.cast_sub hle, hmn, sub_self]); omega
  intro k hk0; by_contra hkne
  let z : H := ∑ j ∈ Finset.range k, s.e j
  have hej : ∀ i ∈ Finset.range k, h (s.e i) z = 1 := fun i hi ↦ by
    dsimp only [z]; rw [h.sum_right, Finset.sum_eq_single i (fun j _ hji ↦ s.orth hji.symm)
      (fun hmem ↦ (hmem hi).elim), s.one i]
  have hzne : z ≠ 0 := fun hz0 ↦ one_ne_zero <| by
    have h01 := hej 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hkne))
    rwa [hz0, h.zero_right, eq_comm] at h01
  have hzz : h z z = (k : K) := by
    change h (∑ i ∈ Finset.range k, s.e i) z = _
    rw [h.sum_left, Finset.sum_congr rfl hej, Finset.sum_const, Finset.card_range, nsmul_one]
  exact hzne (hom.isAnisotropic z (hzz.trans hk0))

private lemma even_odd_decomp (s : OrthonormalSeq hom) :
    let G0 := ClosedSubspace.closure h hom.isAnisotropic (Set.range fun k ↦ s.e (2 * k))
    let G1 := ClosedSubspace.closure h hom.isAnisotropic (Set.range fun k ↦ s.e (2 * k + 1))
    G0 ≤ s.space ∧ G1 ≤ s.space ∧ G0 ≤ G1ᶜ ∧
      (∀ z ∈ s.space, hom.orthoProj G0 z + hom.orthoProj G1 z = z) ∧
      ∀ z ∈ s.space, ∀ w ∈ s.space, h z w =
        h (hom.orthoProj G0 z) (hom.orthoProj G0 w) +
          h (hom.orthoProj G1 z) (hom.orthoProj G1 w) := by
  intro G0 G1
  have hG0 : G0 ≤ s.space := ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨k, rfl⟩; exact s.mem _)
  have hG1 : G1 ≤ s.space := ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨k, rfl⟩; exact s.mem _)
  have hG01 : G0 ≤ G1ᶜ := closure_le_compl_closure_iff.mpr <| by
    rintro _ ⟨k, rfl⟩ _ ⟨m, rfl⟩; exact s.orth (by omega)
  have hsum : ∀ z ∈ s.space, hom.orthoProj G0 z + hom.orthoProj G1 z = z := fun z hz ↦ by
    apply eq_of_mem_closure_of_forall_eq
      (s.space.toSubmodule.add_mem (hG0 (hom.orthoProj_mem G0 z)) (hG1 (hom.orthoProj_mem G1 z))) hz
    rintro _ ⟨m, rfl⟩; rw [h.add_right]; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hm0 : s.e (2 * k) ∈ G0 := ClosedSubspace.subset_closure _ ⟨k, rfl⟩
      rw [← hom.orthoProj_self_adjoint G0, hom.orthoProj_apply_of_mem G0 hm0,
        ← hom.orthoProj_self_adjoint G1, hom.orthoProj_apply_of_mem_compl G1 (hG01 hm0),
        h.zero_left, add_zero]
    · have hm1 : s.e (2 * k + 1) ∈ G1 := ClosedSubspace.subset_closure _ ⟨k, rfl⟩
      rw [← hom.orthoProj_self_adjoint G0,
        hom.orthoProj_apply_of_mem_compl G0 ((Ortholattice.le_compl_iff_le_compl.mp hG01) hm1),
        h.zero_left, zero_add, ← hom.orthoProj_self_adjoint G1, hom.orthoProj_apply_of_mem G1 hm1]
  refine ⟨hG0, hG1, hG01, hsum, fun z hz w hw ↦ ?_⟩
  conv_lhs => rw [← hsum z hz, ← hsum w hw]
  rw [h.add_left, h.add_right, h.add_right,
    (hG01 (hom.orthoProj_mem G0 z)) _ (hom.orthoProj_mem G1 w),
    (apply_eq_zero_comm h).mp ((hG01 (hom.orthoProj_mem G0 w)) _ (hom.orthoProj_mem G1 z)),
    add_zero, zero_add]

private noncomputable def evenOddIso (s t : OrthonormalSeq hom)
    (heg0 : ∀ i j, h (s.e (2 * i)) (t.e (2 * j)) = 0)
    (heg1 : ∀ i j, h (s.e (2 * i + 1)) (t.e (2 * j + 1)) = 0) :
    { Φ : s.space.toSubmodule ≃ₗ[Kᵐᵒᵖ] t.space.toSubmodule //
      (∀ u v, h (Φ u).val (Φ v).val = h u.val v.val) ∧
      ∀ n, (Φ ⟨s.e n, s.mem n⟩).val = t.e n } := by
  let _ : CharZero K := s.charZero
  obtain ⟨hE0, hE1, hE01, hEsum, hEiso⟩ := even_odd_decomp s
  obtain ⟨hG0, hG1, hG01, hGsum, _⟩ := even_odd_decomp t
  let E0 := ClosedSubspace.closure h hom.isAnisotropic (Set.range fun k ↦ s.e (2 * k))
  let E1 := ClosedSubspace.closure h hom.isAnisotropic (Set.range fun k ↦ s.e (2 * k + 1))
  let G0 := ClosedSubspace.closure h hom.isAnisotropic (Set.range fun k ↦ t.e (2 * k))
  let G1 := ClosedSubspace.closure h hom.isAnisotropic (Set.range fun k ↦ t.e (2 * k + 1))
  let S0 := swapIsometry hom two_ne_zero (fun k ↦ s.e (2 * k)) (fun k ↦ t.e (2 * k))
    (fun _ ↦ s.ne_zero _) (fun _ ↦ t.ne_zero _) (fun {_ _} hij ↦ s.orth (by omega))
    (fun {_ _} hij ↦ t.orth (by omega)) heg0 (fun _ ↦ by rw [s.one, t.one])
  let S1 := swapIsometry hom two_ne_zero (fun k ↦ s.e (2 * k + 1)) (fun k ↦ t.e (2 * k + 1))
    (fun _ ↦ s.ne_zero _) (fun _ ↦ t.ne_zero _) (fun {_ _} hij ↦ s.orth (by omega))
    (fun {_ _} hij ↦ t.orth (by omega)) heg1 (fun _ ↦ by rw [s.one, t.one])
  let pE0 (z : H) : E0.toSubmodule := ⟨hom.orthoProj E0 z, hom.orthoProj_mem E0 z⟩
  let pE1 (z : H) : E1.toSubmodule := ⟨hom.orthoProj E1 z, hom.orthoProj_mem E1 z⟩
  let pG0 (z : H) : G0.toSubmodule := ⟨hom.orthoProj G0 z, hom.orthoProj_mem G0 z⟩
  let pG1 (z : H) : G1.toSubmodule := ⟨hom.orthoProj G1 z, hom.orthoProj_mem G1 z⟩
  let L (z : H) : H := (S0.val (pE0 z)).val + (S1.val (pE1 z)).val
  let Linv (z : H) : H := (S0.val.symm (pG0 z)).val + (S1.val.symm (pG1 z)).val
  have hleft : ∀ u : s.space.toSubmodule, Linv (L u.val) = u.val := fun u ↦ by
    let w0 := S0.val (pE0 u.val); let w1 := S1.val (pE1 u.val)
    have hp0 : pG0 (w0.val + w1.val) = w0 := Subtype.ext <| by
      change hom.orthoProj G0 _ = _
      rw [map_add, hom.orthoProj_apply_of_mem G0 w0.property,
        hom.orthoProj_apply_of_mem_compl G0
          ((Ortholattice.le_compl_iff_le_compl.mp hG01) w1.property),
        add_zero]
    have hp1 : pG1 (w0.val + w1.val) = w1 := Subtype.ext <| by
      change hom.orthoProj G1 _ = _
      rw [map_add, hom.orthoProj_apply_of_mem_compl G1 (hG01 w0.property),
        hom.orthoProj_apply_of_mem G1 w1.property, zero_add]
    calc Linv (L u.val) = (S0.val.symm w0).val + (S1.val.symm w1).val := by
          change (S0.val.symm (pG0 (w0.val + w1.val))).val +
              (S1.val.symm (pG1 (w0.val + w1.val))).val = _
          rw [congrArg (fun x ↦ (S0.val.symm x).val) hp0,
            congrArg (fun x ↦ (S1.val.symm x).val) hp1]
      _ = u.val := by
          rw [S0.val.symm_apply_apply, S1.val.symm_apply_apply]; exact hEsum u.val u.property
  have hright : ∀ v : t.space.toSubmodule, L (Linv v.val) = v.val := fun v ↦ by
    let u0 := S0.val.symm (pG0 v.val); let u1 := S1.val.symm (pG1 v.val)
    have hp0 : pE0 (u0.val + u1.val) = u0 := Subtype.ext <| by
      change hom.orthoProj E0 _ = _
      rw [map_add, hom.orthoProj_apply_of_mem E0 u0.property,
        hom.orthoProj_apply_of_mem_compl E0
          ((Ortholattice.le_compl_iff_le_compl.mp hE01) u1.property),
        add_zero]
    have hp1 : pE1 (u0.val + u1.val) = u1 := Subtype.ext <| by
      change hom.orthoProj E1 _ = _
      rw [map_add, hom.orthoProj_apply_of_mem_compl E1 (hE01 u0.property),
        hom.orthoProj_apply_of_mem E1 u1.property, zero_add]
    calc L (Linv v.val) = (S0.val u0).val + (S1.val u1).val := by
          change (S0.val (pE0 (u0.val + u1.val))).val +
              (S1.val (pE1 (u0.val + u1.val))).val = _
          rw [congrArg (fun x ↦ (S0.val x).val) hp0, congrArg (fun x ↦ (S1.val x).val) hp1]
      _ = v.val := by
          rw [S0.val.apply_symm_apply, S1.val.apply_symm_apply]; exact hGsum v.val v.property
  refine ⟨{
    toFun := fun u ↦
      ⟨L u.val, t.space.toSubmodule.add_mem (hG0 (S0.val _).property) (hG1 (S1.val _).property)⟩
    invFun := fun v ↦
      ⟨Linv v.val,
        s.space.toSubmodule.add_mem (hE0 (S0.val.symm _).property) (hE1 (S1.val.symm _).property)⟩
    left_inv := fun u ↦ Subtype.ext (hleft u)
    right_inv := fun v ↦ Subtype.ext (hright v)
    map_add' := fun u₁ u₂ ↦ Subtype.ext <| by
      have h0 : pE0 (u₁.val + u₂.val) = pE0 u₁.val + pE0 u₂.val := Subtype.ext (map_add _ _ _)
      have h1 : pE1 (u₁.val + u₂.val) = pE1 u₁.val + pE1 u₂.val := Subtype.ext (map_add _ _ _)
      change (S0.val (pE0 (u₁.val + u₂.val))).val + (S1.val (pE1 (u₁.val + u₂.val))).val = _
      rw [congrArg (fun x ↦ (S0.val x).val) h0,
        congrArg (fun x ↦ (S1.val x).val) h1, map_add, map_add]
      exact add_add_add_comm _ _ _ _
    map_smul' := fun a u ↦ Subtype.ext <| by
      have h0 : pE0 (a • u.val) = a • pE0 u.val := Subtype.ext (map_smul _ _ _)
      have h1 : pE1 (a • u.val) = a • pE1 u.val := Subtype.ext (map_smul _ _ _)
      change (S0.val (pE0 (a • u.val))).val + (S1.val (pE1 (a • u.val))).val = _
      rw [congrArg (fun x ↦ (S0.val x).val) h0,
        congrArg (fun x ↦ (S1.val x).val) h1, map_smul, map_smul]
      exact (smul_add a _ _).symm
  }, ⟨fun u v ↦ ?_, fun n ↦ ?_⟩⟩
  · change h ((S0.val (pE0 u.val)).val + (S1.val (pE1 u.val)).val)
      ((S0.val (pE0 v.val)).val + (S1.val (pE1 v.val)).val) = h u.val v.val
    rw [h.add_left, h.add_right, h.add_right, (hG01 (S0.val _).property) _ (S1.val _).property,
      (apply_eq_zero_comm h).mp ((hG01 (S0.val _).property) _ (S1.val _).property),
      add_zero, zero_add, S0.property.1, S1.property.1, ← hEiso u.val u.property v.val v.property]
  · change (S0.val (pE0 (s.e n))).val + (S1.val (pE1 (s.e n))).val = t.e n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hm0 : s.e (2 * k) ∈ E0 := ClosedSubspace.subset_closure _ ⟨k, rfl⟩
      have he0 : pE0 (s.e (2 * k)) = ⟨s.e (2 * k), hm0⟩ :=
        Subtype.ext (hom.orthoProj_apply_of_mem E0 hm0)
      have he1 : pE1 (s.e (2 * k)) = 0 :=
        Subtype.ext (hom.orthoProj_apply_of_mem_compl E1 (hE01 hm0))
      rw [congrArg (fun x ↦ (S0.val x).val) he0, congrArg (fun x ↦ (S1.val x).val) he1,
        map_zero, ZeroMemClass.coe_zero, add_zero, S0.property.2 k]
    · have hm1 : s.e (2 * k + 1) ∈ E1 := ClosedSubspace.subset_closure _ ⟨k, rfl⟩
      have he0 : pE0 (s.e (2 * k + 1)) = 0 := Subtype.ext
        (hom.orthoProj_apply_of_mem_compl E0 ((Ortholattice.le_compl_iff_le_compl.mp hE01) hm1))
      have he1 : pE1 (s.e (2 * k + 1)) = ⟨s.e (2 * k + 1), hm1⟩ :=
        Subtype.ext (hom.orthoProj_apply_of_mem E1 hm1)
      rw [congrArg (fun x ↦ (S0.val x).val) he0, congrArg (fun x ↦ (S1.val x).val) he1,
        map_zero, ZeroMemClass.coe_zero, zero_add, S1.property.2 k]

private def rowIdx (m n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * Nat.pair m (n / 2) + 1 else 2 * (Nat.pair m (n / 2) + 1)

private lemma rowIdx_inj {m₁ n₁ m₂ n₂ : ℕ} (hEq : rowIdx m₁ n₁ = rowIdx m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  dsimp only [rowIdx] at hEq; split_ifs at hEq with h1 h2 h2
  · obtain ⟨hm, _⟩ := Nat.pair_eq_pair.mp (by omega : Nat.pair m₁ (n₁ / 2) = Nat.pair m₂ (n₂ / 2))
    exact ⟨hm, by omega⟩
  · omega
  · omega
  · obtain ⟨hm, _⟩ := Nat.pair_eq_pair.mp (by omega : Nat.pair m₁ (n₁ / 2) = Nat.pair m₂ (n₂ / 2))
    exact ⟨hm, by omega⟩

private def OrthonormalSeq.row (s : OrthonormalSeq hom) (m : ℕ) : OrthonormalSeq hom where
  e n := s.e (rowIdx m n)
  orth {_ _} hij := s.orth fun hEq ↦ hij (rowIdx_inj hEq).2
  one i := s.one (rowIdx m i)

private lemma OrthonormalSeq.row_le (s : OrthonormalSeq hom) (m : ℕ) :
    (s.row m).space ≤ s.space :=
  ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact s.mem _)

private lemma OrthonormalSeq.row_perp (s : OrthonormalSeq hom) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    (s.row m₁).space ≤ (s.row m₂).spaceᶜ :=
  closure_le_compl_closure_iff.mpr <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact s.orth fun hEq ↦ hm (rowIdx_inj hEq).1

private noncomputable def OrthonormalSeq.rowIso (s : OrthonormalSeq hom) (m : ℕ) :
    { Φ : s.space.toSubmodule ≃ₗ[Kᵐᵒᵖ] (s.row m).space.toSubmodule //
      (∀ u v, h (Φ u).val (Φ v).val = h u.val v.val) ∧
      ∀ n, (Φ ⟨s.e n, s.mem n⟩).val = (s.row m).e n } :=
  evenOddIso s (s.row m) (fun i j ↦ s.orth (by dsimp only [row, rowIdx]; simp; omega))
    (fun i j ↦ s.orth (by
      have hm : (2 * j + 1) % 2 = 1 := by omega
      dsimp only [row, rowIdx]; simp [hm]; omega))

private lemma OrthonormalSeq.row_cone (s : OrthonormalSeq hom) (m : ℕ) :
    (s.row m).cone = s.cone := by
  ext a; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, s.row_le m hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; let Φ := s.rowIso m
    exact ⟨(Φ.val ⟨z, hz⟩).val, (Φ.val ⟨z, hz⟩).property, Φ.property.1 ⟨z, hz⟩ ⟨z, hz⟩⟩

private lemma OrthonormalSeq.zero_mem (s : OrthonormalSeq hom) : (0 : K) ∈ s.cone :=
  ⟨0, s.space.toSubmodule.zero_mem, h.zero_left 0⟩

private lemma OrthonormalSeq.one_mem (s : OrthonormalSeq hom) : (1 : K) ∈ s.cone :=
  ⟨s.e 0, s.mem 0, s.one 0⟩

private lemma OrthonormalSeq.conj (s : OrthonormalSeq hom) (c : K) {a : K} (ha : a ∈ s.cone) :
    star c * a * c ∈ s.cone := by
  obtain ⟨z, hz, rfl⟩ := ha
  exact ⟨op c • z, s.space.toSubmodule.smul_mem (op c) hz,
    by rw [h.op_smul_left, h.op_smul_right, mul_assoc]⟩

private lemma OrthonormalSeq.add (s : OrthonormalSeq hom) {a b : K}
    (ha : a ∈ s.cone) (hb : b ∈ s.cone) : a + b ∈ s.cone := by
  obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
  let Φ0 := s.rowIso 0; let Φ1 := s.rowIso 1
  have huv := (s.row_perp (by decide : 0 ≠ 1) (Φ0.val ⟨u, hu⟩).property) _ (Φ1.val ⟨v, hv⟩).property
  refine ⟨(Φ0.val ⟨u, hu⟩).val + (Φ1.val ⟨v, hv⟩).val, s.space.toSubmodule.add_mem
    (s.row_le 0 (Φ0.val ⟨u, hu⟩).property) (s.row_le 1 (Φ1.val ⟨v, hv⟩).property), ?_⟩
  rw [h.add_left, h.add_right, h.add_right, huv, (apply_eq_zero_comm h).mp huv, add_zero, zero_add,
    Φ0.property.1 ⟨u, hu⟩ ⟨u, hu⟩, Φ1.property.1 ⟨v, hv⟩ ⟨v, hv⟩]

private lemma OrthonormalSeq.pointed (s : OrthonormalSeq hom) (a : K) :
    a ∈ s.cone ∧ -a ∈ s.cone ↔ a = 0 := by
  refine ⟨fun ⟨⟨u, hu, huEq⟩, ⟨v, hv, hvEq⟩⟩ ↦ ?_, fun h0 ↦ by
    subst h0; rw [neg_zero]; exact ⟨s.zero_mem, s.zero_mem⟩⟩
  let Φ0 := s.rowIso 0; let Φ1 := s.rowIso 1
  let u' := (Φ0.val ⟨u, hu⟩).val; let v' := (Φ1.val ⟨v, hv⟩).val
  have huv := (s.row_perp (by decide : 0 ≠ 1) (Φ0.val ⟨u, hu⟩).property) v'
    (Φ1.val ⟨v, hv⟩).property
  have huv0 : u' + v' = 0 := hom.isAnisotropic (u' + v') <| by
    rw [h.add_left, h.add_right, h.add_right, huv, (apply_eq_zero_comm h).mp huv, add_zero,
      zero_add, Φ0.property.1 ⟨u, hu⟩ ⟨u, hu⟩, Φ1.property.1 ⟨v, hv⟩ ⟨v, hv⟩,
      huEq, hvEq, add_neg_cancel]
  calc a = h u' u' := huEq.symm.trans (Φ0.property.1 ⟨u, hu⟩ ⟨u, hu⟩).symm
    _ = h u' (u' + v') := by rw [h.add_right, huv, add_zero]
    _ = 0 := by rw [huv0, h.zero_right]

private lemma OrthonormalSeq.sum_mem (s : OrthonormalSeq hom) {ι : Type*} (F : Finset ι)
    (f : ι → K) (hf : ∀ i ∈ F, f i ∈ s.cone) : ∑ i ∈ F, f i ∈ s.cone := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using s.zero_mem
  | insert x F hx ih =>
    rw [Finset.sum_insert hx]
    exact s.add (hf x (Finset.mem_insert_self x F))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma OrthonormalSeq.nat_mul (s : OrthonormalSeq hom) (n : ℕ) {a : K} (ha : a ∈ s.cone) :
    (n : K) * a ∈ s.cone := by
  induction n with
  | zero => simpa using s.zero_mem
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact s.add ih ha

private lemma OrthonormalSeq.rat_mul (s : OrthonormalSeq hom) {q : ℚ} (hq : 0 ≤ q) {a : K}
    (ha : a ∈ s.cone) : (q : K) * a ∈ s.cone := by
  let _ : CharZero K := s.charZero
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hq)
  let d : ℕ := q.den; have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul := s.nat_mul (n * d)
    (by simpa only [star_inv₀, star_natCast] using s.conj (d : K)⁻¹ ha)
  have hq_eq : (q : K) = (n : K) * (d : K)⁻¹ := by
    rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, hn,
      Int.cast_natCast, div_eq_mul_inv]
  rwa [show ((n * d : ℕ) : K) * ((d : K)⁻¹ * a * (d : K)⁻¹) = (q : K) * a by
    rw [hq_eq, Nat.cast_mul, mul_assoc (n : K), ← mul_assoc (d : K), ← mul_assoc (d : K),
      mul_inv_cancel₀ hd0, one_mul, mul_assoc]
    exact congrArg ((n : K) * ·) (Nat.commute_cast a d).inv_right₀.eq] at hmul

private lemma OrthonormalSeq.rat_mem (s : OrthonormalSeq hom) {q : ℚ} (hq : 0 ≤ q) :
    (q : K) ∈ s.cone := by simpa only [mul_one] using s.rat_mul hq s.one_mem

private lemma OrthonormalSeq.const_eq_zero (s : OrthonormalSeq hom) (q : H) (c : K)
    (hq : ∀ n, h (s.e n) q = c) : c = 0 := by
  let t : OrthonormalSeq hom :=
    ⟨fun n ↦ s.e (n + 1), fun {_ _} hij ↦ s.orth (by omega), fun i ↦ s.one (i + 1)⟩
  let S_iso := evenOddIso s t (fun _ _ ↦ s.orth (by omega)) (fun _ _ ↦ s.orth (by omega))
  let q0 : H := hom.orthoProj s.space q; have hq0_mem : q0 ∈ s.space := hom.orthoProj_mem s.space q
  have hq0_pair : ∀ n, h (s.e n) q0 = c := fun n ↦ by
    rw [← hom.orthoProj_self_adjoint s.space, hom.orthoProj_apply_of_mem s.space (s.mem n), hq n]
  let Sq0 : H := (S_iso.val ⟨q0, hq0_mem⟩).val
  have hSq0_E : Sq0 ∈ s.space :=
    (ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact s.mem (n + 1)))
      (S_iso.val ⟨q0, hq0_mem⟩).property
  have he0_Sq0 : h (s.e 0) Sq0 = 0 := (mem_closure_compl_iff.mpr <| by
    rintro _ ⟨n, rfl⟩; exact s.orth (by omega) : s.e 0 ∈ t.spaceᶜ)
    Sq0 (S_iso.val ⟨q0, hq0_mem⟩).property
  have hq0_eq : op c • s.e 0 + Sq0 = q0 := by
    apply eq_of_mem_closure_of_forall_eq (s.space.toSubmodule.add_mem
      (s.space.toSubmodule.smul_mem (op c) (s.mem 0)) hSq0_E) hq0_mem
    rintro _ ⟨m, rfl⟩; rw [h.add_right, h.op_smul_right, hq0_pair m]
    cases m with
    | zero => rw [s.one 0, one_mul, he0_Sq0, add_zero]
    | succ k =>
      dsimp only [Sq0]; rw [s.orth (by omega : k + 1 ≠ 0), zero_mul, zero_add]
      have hSk : s.e (k + 1) = (S_iso.val ⟨s.e k, s.mem k⟩).val := (S_iso.property.2 k).symm
      rw [hSk, S_iso.property.1 ⟨s.e k, s.mem k⟩ ⟨q0, hq0_mem⟩, hq0_pair k]
  have hpyth : h q0 q0 = star c * c + h q0 q0 := by
    conv_lhs => rw [← hq0_eq]
    have ho1 : h (op c • s.e 0) Sq0 = 0 := by rw [h.op_smul_left, he0_Sq0, mul_zero]
    rw [h.add_left, h.add_right, h.add_right, ho1, (apply_eq_zero_comm h).mp ho1, add_zero,
      zero_add, h.op_smul_left, h.op_smul_right, s.one 0, one_mul,
      S_iso.property.1 ⟨q0, hq0_mem⟩ ⟨q0, hq0_mem⟩]
  exact star_mul_self_eq_zero_iff.mp
    (by simpa only [sub_self, add_sub_cancel_right] using congrArg (· - h q0 q0) hpyth.symm)

end OrthonormalCone

/-- **Unilateral shift and positive-cone lemma**: if `e : ℕ → H` is an `h`-orthonormal sequence in
an orthomodular space `(K, H, h)`, then `K` has characteristic zero, the represented cone
`P = {h z z | z ∈ {e_n}⊥⊥}` is a pointed `ℚ≥0`-convex `star`-cone containing `0` and `1`, and any
vector `q : H` having constant pairings `h (e n) q = c` for all `n : ℕ` satisfies `c = 0`. -/
theorem unilateralShift_const_pairing_eq_zero {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (e : ℕ → H)
    (he_orth : Pairwise fun i j ↦ h (e i) (e j) = 0) (he_one : ∀ i, h (e i) (e i) = 1) :
    (let P : Set K :=
      {a : K | ∃ z ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e), h z z = a}
    CharZero K ∧ 0 ∈ P ∧ 1 ∈ P ∧ (∀ a ∈ P, ∀ b ∈ P, a + b ∈ P) ∧
      (∀ a : K, a ∈ P ∧ -a ∈ P ↔ a = 0) ∧ (∀ (c : K), ∀ a ∈ P, star c * a * c ∈ P) ∧
      (∀ (q : ℚ), 0 ≤ q → ∀ a ∈ P, (q : K) * a ∈ P) ∧
      ∀ (q : H) (c : K), (∀ n, h (e n) q = c) → c = 0) :=
  let s : OrthonormalSeq hom := ⟨e, he_orth, he_one⟩
  ⟨s.charZero, s.zero_mem, s.one_mem, fun _ ha _ hb ↦ s.add ha hb, s.pointed, s.conj,
    fun _ hq _ ha ↦ s.rat_mul hq ha, s.const_eq_zero⟩

end SwapAndShift

/-! ### Orthomodular Riesz–Fischer Theorem -/

section RieszFischer

private lemma ortho_partial_sum_decomp {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s : OrthonormalSeq hom)
    (c : ℕ → K) (hc_sa : ∀ n, star (c n) = c n) {x : H} (hxE : x ∈ s.space)
    (hxc : ∀ n, h (s.e n) x = c n) (M : ℕ) :
    let rem := x - ∑ j ∈ Finset.range M, op (c j) • s.e j
    rem ∈ s.space ∧ (∀ n, h (s.e n) rem = if n < M then 0 else c n) ∧
      h x x = (∑ j ∈ Finset.range M, c j ^ 2) + h rem rem := by
  let sM : H := ∑ j ∈ Finset.range M, op (c j) • s.e j; let rem : H := x - sM
  have hsM_E : sM ∈ s.space :=
    s.space.toSubmodule.sum_mem fun j _ ↦ s.space.toSubmodule.smul_mem _ (s.mem j)
  have he_sM : ∀ n, h (s.e n) sM = if n < M then c n else 0 := fun n ↦ by
    dsimp only [sM]; rw [h.sum_right]; split_ifs with hnM
    · rw [Finset.sum_eq_single n (fun j _ hjn ↦ by rw [h.op_smul_right, s.orth hjn.symm, zero_mul])
        (fun hmem ↦ (hmem (Finset.mem_range.mpr hnM)).elim), h.op_smul_right, s.one n, one_mul]
    · exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [h.op_smul_right, s.orth (by omega), zero_mul]
  have he_rem : ∀ n, h (s.e n) rem = if n < M then 0 else c n := fun n ↦ by
    dsimp only [rem]; rw [h.sub_right, hxc n, he_sM n]; split_ifs <;> simp
  have hsM_rem : h sM rem = 0 := by
    dsimp only [sM]; rw [h.sum_left]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [h.op_smul_left, he_rem j]; simp [hj]
  have hsM_self : h sM sM = ∑ j ∈ Finset.range M, c j ^ 2 := by
    dsimp only [sM]; rw [h.sum_left]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [h.op_smul_left, he_sM j]; simp [hj, hc_sa j, sq]
  refine ⟨s.space.toSubmodule.sub_mem hxE hsM_E, he_rem, ?_⟩
  conv_lhs => rw [← add_sub_cancel sM x]
  rw [h.add_left, h.add_right, h.add_right, hsM_rem, (apply_eq_zero_comm h).mp hsM_rem, add_zero,
    zero_add, hsM_self]

private lemma rieszFischer_core_nonzero {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s tf : OrthonormalSeq hom)
    (hf_sub : Set.range tf.e ⊆ Set.range (s.row 1).e)
    (c : ℕ → K) (hc_ne : ∀ n, c n ≠ 0) (hc_sa : ∀ n, star (c n) = c n)
    (hc_comm : ∀ m n, c m * c n = c n * c m)
    (hc_bdd : ∀ N, 1 - ∑ j ∈ Finset.range N, c j ^ 2 ∈ s.cone) :
    ∃ x ∈ tf.space, (∀ n, h (tf.e n) x = c n) ∧ 16 - h x x ∈ s.cone := by
  let _ : CharZero K := s.charZero
  have hF0_row1 : tf.space ≤ (s.row 1).space :=
    ClosedSubspace.closure_le_iff.mpr (hf_sub.trans (ClosedSubspace.subset_closure _))
  let half : K := (2 : K)⁻¹; have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hhalf_sa : star half = half := by dsimp only [half]; rw [star_inv₀, star_ofNat]
  have hhalf_comm : ∀ u : K, Commute half u := fun u ↦ (Commute.ofNat_left 2 u).inv_left₀
  let d : ℕ → K := fun n ↦ half * c n
  have hd_ne : ∀ n, d n ≠ 0 := fun n ↦ mul_ne_zero (inv_ne_zero h2ne) (hc_ne n)
  have hd_sa : ∀ n, star (d n) = d n := fun n ↦ by
    dsimp only [d]; rw [star_mul, hc_sa n, hhalf_sa, (hhalf_comm (c n)).eq]
  have hd_comm : ∀ m n, Commute (d m) (d n) := fun m n ↦
    ((hhalf_comm _).mul_right (hhalf_comm _)).mul_left ((hhalf_comm _).symm.mul_right (hc_comm m n))
  let S : ℕ → K := fun N ↦ ∑ j ∈ Finset.range N, d j ^ 2
  have hS_sa : ∀ N, star (S N) = S N := fun N ↦ by
    dsimp only [S]; rw [star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sq, star_mul, hd_sa, ← sq]
  have hd_comm_S : ∀ m N, Commute (d m) (S N) := fun m N ↦
    Commute.sum_right _ _ _ fun j _ ↦ (hd_comm m j).pow_right 2
  have h1_sub_S : ∀ N, 1 - S N ∈ s.cone := fun N ↦ by
    have h4 : half * half = ((1 / 4 : ℚ) : K) := by
      dsimp only [half]
      rw [show (2 : K) = ((2 : ℚ) : K) by norm_num, ← Rat.cast_inv, ← Rat.cast_mul]; norm_num
    have hd_sq : S N = ((1 / 4 : ℚ) : K) * ∑ j ∈ Finset.range N, c j ^ 2 := by
      dsimp only [S, d]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq, mul_assoc, ← mul_assoc (c j), (hhalf_comm (c j)).symm.eq, mul_assoc,
        ← mul_assoc half half, h4, sq]
    rw [show 1 - S N = ((3 / 4 : ℚ) : K) + ((1 / 4 : ℚ) : K) * (1 - ∑ j ∈ Finset.range N, c j ^ 2)
      by rw [hd_sq, mul_sub, mul_one, ← add_sub_assoc]; congr 1; norm_num]
    exact s.add (s.rat_mem (by norm_num)) (s.rat_mul (by norm_num) (hc_bdd N))
  let a : ℕ → K := fun n ↦ 1 + S n; let b : ℕ → K := fun n ↦ 1 + S (n + 1)
  have ha_sa : ∀ n, star (a n) = a n := fun n ↦ by dsimp only [a]; rw [star_add, star_one, hS_sa]
  have hd_comm_a : ∀ m n, Commute (d m) (a n) := fun m n ↦
    (Commute.one_right (d m)).add_right (hd_comm_S m n)
  have h4_ab : ∀ n, 4 - a n * b n ∈ s.cone := fun n ↦ by
    have h2b : 2 - b n = 1 - S (n + 1) := by
      dsimp only [b]
      rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm, add_sub_add_left_eq_sub]
    have h2a : 2 - a n = 1 - S n := by
      dsimp only [a]
      rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm, add_sub_add_left_eq_sub]
    have ha_mul : a n * (2 - b n) ∈ s.cone := by
      dsimp only [a]; rw [add_mul, one_mul, Finset.sum_mul]
      refine s.add (h2b ▸ h1_sub_S (n + 1)) (s.sum_mem _ _ fun j _ ↦ ?_)
      have hcj : Commute (d j) (2 - b n) :=
        h2b ▸ (Commute.one_right (d j)).sub_right (hd_comm_S j (n + 1))
      rw [show d j ^ 2 * (2 - b n) = star (d j) * (2 - b n) * d j by
        rw [sq, mul_assoc, hcj.eq, ← mul_assoc, hd_sa j]]
      exact s.conj (d j) (h2b ▸ h1_sub_S (n + 1))
    rw [show (4 : K) - a n * b n = (2 : ℕ) * (2 - a n) + a n * (2 - b n) by
      push_cast; rw [mul_sub, mul_sub, (Commute.ofNat_left 2 (a n)).eq,
        show (2 : K) * 2 = 4 by norm_num]; abel]
    exact s.add (s.nat_mul 2 (h2a ▸ h1_sub_S n)) ha_mul
  let r0 := s.row 0
  let psum : ℕ → H := fun m ↦ r0.e 0 + ∑ j ∈ Finset.range m, op (d j) • r0.e (j + 1)
  have hs_mem : ∀ m, psum m ∈ r0.space := fun m ↦
    r0.space.toSubmodule.add_mem (r0.mem 0)
      (r0.space.toSubmodule.sum_mem fun j _ ↦ r0.space.toSubmodule.smul_mem _ (r0.mem (j + 1)))
  have hs_orth_gt : ∀ m k, m ≤ k → h (r0.e (k + 1)) (psum m) = 0 := fun m k hmk ↦ by
    dsimp only [psum]; rw [h.add_right, r0.orth (by omega : k + 1 ≠ 0), zero_add, h.sum_right]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [h.op_smul_right, r0.orth (by omega), zero_mul]
  have hs_pair_lt : ∀ m k, k < m → h (r0.e (k + 1)) (psum m) = d k := fun m k hkm ↦ by
    dsimp only [psum]; rw [h.add_right, r0.orth (by omega : k + 1 ≠ 0), zero_add, h.sum_right,
      Finset.sum_eq_single k (fun j _ hjk ↦ by rw [h.op_smul_right, r0.orth (by omega), zero_mul])
        (fun hmem ↦ (hmem (Finset.mem_range.mpr hkm)).elim), h.op_smul_right, r0.one, one_mul]
  have hs_r0 : ∀ m, h (r0.e 0) (psum m) = 1 := fun m ↦ by
    dsimp only [psum]; rw [h.add_right, r0.one 0, h.sum_right, Finset.sum_eq_zero, add_zero]
    intro j _; rw [h.op_smul_right, r0.orth (by omega : 0 ≠ j + 1), zero_mul]
  have hs_le : ∀ m M, m ≤ M → h (psum m) (psum M) = a m := fun m M hmM ↦ by
    change h (r0.e 0 + ∑ j ∈ Finset.range m, op (d j) • r0.e (j + 1)) (psum M) = 1 + S m
    rw [h.add_left, hs_r0 M, h.sum_left]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [h.op_smul_left, hs_pair_lt M j (lt_of_lt_of_le hj hmM), hd_sa, sq]
  let v : ℕ → H := fun n ↦ psum n - op ((d n)⁻¹ * a n) • r0.e (n + 1)
  have hv_mem : ∀ n, v n ∈ r0.space := fun n ↦
    r0.space.toSubmodule.sub_mem (hs_mem n) (r0.space.toSubmodule.smul_mem _ (r0.mem (n + 1)))
  have hv_r0 : ∀ n, h (v n) (r0.e 0) = 1 := fun n ↦ by
    dsimp only [v]; rw [h.sub_left, ← h.star_apply (r0.e 0) (psum n), hs_r0 n, star_one,
      h.op_smul_left, r0.orth (by omega : n + 1 ≠ 0), mul_zero, sub_zero]
  have hv_orth : Pairwise fun m n ↦ h (v m) (v n) = 0 := by
    have hlt : ∀ m n, m < n → h (v m) (v n) = 0 := fun m n hmn ↦ by
      dsimp only [v]
      have h1 : h (psum m) (r0.e (n + 1)) = 0 := (apply_eq_zero_comm h).mp (hs_orth_gt m n hmn.le)
      rw [h.sub_left, h.sub_right, h.sub_right, h.op_smul_right, h.op_smul_left, h.op_smul_left,
        h.op_smul_right, h1, zero_mul, sub_zero, r0.orth (by omega : m + 1 ≠ n + 1), zero_mul,
        mul_zero, sub_zero, hs_le m n hmn.le, hs_pair_lt n m hmn, star_mul, ha_sa m, star_inv₀,
        hd_sa m, mul_assoc, inv_mul_cancel₀ (hd_ne m), mul_one, sub_self]
    intro m n hmn; rcases lt_trichotomy m n with hlt' | rfl | hgt'
    · exact hlt m n hlt'
    · exact (hmn rfl).elim
    · exact (apply_eq_zero_comm h).mp (hlt n m hgt')
  have hv_self : ∀ n, h (v n) (v n) = (d n)⁻¹ * (a n * b n) * (d n)⁻¹ := fun n ↦ by
    dsimp only [v]
    have ho : h (r0.e (n + 1)) (psum n) = 0 := hs_orth_gt n n le_rfl
    have ho' : h (psum n) (r0.e (n + 1)) = 0 := (apply_eq_zero_comm h).mp ho
    rw [h.sub_left, h.sub_right, h.sub_right, hs_le n n le_rfl, h.op_smul_right, h.op_smul_left,
      h.op_smul_left, h.op_smul_right, ho, ho', r0.one, zero_mul, mul_zero, one_mul, sub_zero,
      zero_sub, sub_neg_eq_add, star_mul, ha_sa n, star_inv₀, hd_sa n]
    have hbn : b n = a n + d n * d n := by
      dsimp only [a, b, S]; rw [Finset.sum_range_succ, sq, add_assoc]
    have hca : Commute ((d n)⁻¹) (a n) := (hd_comm_a n n).inv_left₀
    conv_rhs => rw [hbn, mul_add (a n), mul_add ((d n)⁻¹), add_mul _ _ ((d n)⁻¹)]
    have ht1 : (d n)⁻¹ * (a n * a n) * (d n)⁻¹ = a n * (d n)⁻¹ * ((d n)⁻¹ * a n) := by
      calc (d n)⁻¹ * (a n * a n) * (d n)⁻¹ = ((d n)⁻¹ * a n) * (a n * (d n)⁻¹) := by
            rw [← mul_assoc ((d n)⁻¹) (a n) (a n), mul_assoc ((d n)⁻¹ * a n)]
        _ = (a n * (d n)⁻¹) * ((d n)⁻¹ * a n) := congrArg₂ (· * ·) hca.eq hca.symm.eq
    have ht2 : (d n)⁻¹ * (a n * (d n * d n)) * (d n)⁻¹ = a n := by
      calc (d n)⁻¹ * (a n * (d n * d n)) * (d n)⁻¹ =
            (((d n)⁻¹ * a n) * d n) * (d n * (d n)⁻¹) := by
            rw [← mul_assoc ((d n)⁻¹) (a n), ← mul_assoc ((d n)⁻¹ * a n),
              mul_assoc (((d n)⁻¹ * a n) * d n)]
        _ = a n := by
            rw [hca.eq, mul_assoc (a n), inv_mul_cancel₀ (hd_ne n), mul_inv_cancel₀ (hd_ne n),
              mul_one, mul_one]
    rw [ht1, ht2, add_comm]
  have hy_cone : ∀ n, (d n)⁻¹ * (4 - a n * b n) * (d n)⁻¹ ∈ s.cone := fun n ↦ by
    simpa only [star_inv₀, hd_sa n] using s.conj ((d n)⁻¹) (h4_ab n)
  choose z_pad hz_pad_mem hz_pad_eq using hy_cone
  let y : ℕ → H := fun n ↦ ((s.rowIso (n + 2)).val ⟨z_pad n, hz_pad_mem n⟩).val
  have hy_mem : ∀ n, y n ∈ (s.row (n + 2)).space := fun n ↦
    ((s.rowIso (n + 2)).val ⟨z_pad n, hz_pad_mem n⟩).property
  have hy_self : ∀ n, h (y n) (y n) = (d n)⁻¹ * (4 - a n * b n) * (d n)⁻¹ := fun n ↦
    ((s.rowIso (n + 2)).property.1 _ _).trans (hz_pad_eq n)
  let g : ℕ → H := fun n ↦ v n + y n
  have hg_E : ∀ n, g n ∈ s.space := fun n ↦
    s.space.toSubmodule.add_mem (s.row_le 0 (hv_mem n)) (s.row_le (n + 2) (hy_mem n))
  have hvy_orth : ∀ m n, h (v m) (y n) = 0 := fun m n ↦
    (s.row_perp (by omega : 0 ≠ n + 2) (hv_mem m)) _ (hy_mem n)
  have hy_orth : Pairwise fun m n ↦ h (y m) (y n) = 0 := fun {m n} hmn ↦
    (s.row_perp (by omega : m + 2 ≠ n + 2) (hy_mem m)) _ (hy_mem n)
  have hg_orth : Pairwise fun m n ↦ h (g m) (g n) = 0 := fun {m n} hmn ↦ by
    dsimp only [g]; rw [h.add_left, h.add_right, h.add_right, hv_orth hmn, hvy_orth m n,
      (apply_eq_zero_comm h).mp (hvy_orth n m), hy_orth hmn, add_zero, add_zero]
  have hg_self : ∀ n, h (g n) (g n) = (2 * (d n)⁻¹) ^ 2 := fun n ↦ by
    dsimp only [g]; rw [h.add_left, h.add_right, h.add_right, hvy_orth n n,
      (apply_eq_zero_comm h).mp (hvy_orth n n), add_zero, zero_add, hv_self n, hy_self n,
      ← add_mul, ← mul_add, add_sub_cancel, sq, show (4 : K) = 2 * 2 by norm_num,
      ← mul_assoc ((d n)⁻¹) 2 2, (Commute.ofNat_left 2 ((d n)⁻¹)).symm.eq,
      mul_assoc (2 * (d n)⁻¹)]
  have hg_ne : ∀ n, g n ≠ 0 := fun n h0 ↦ mul_ne_zero h2ne (inv_ne_zero (hd_ne n))
    (mul_self_eq_zero.mp (by rw [← sq, ← hg_self n, h0, h.zero_right]))
  let f' : ℕ → H := fun n ↦ op (2 * (d n)⁻¹) • tf.e n
  have hf'_ne : ∀ n, f' n ≠ 0 := fun n h0 ↦ by
    have h0' := congrArg (h (tf.e n)) h0
    dsimp only [f'] at h0'; rw [h.op_smul_right, tf.one n, one_mul, h.zero_right] at h0'
    exact mul_ne_zero h2ne (inv_ne_zero (hd_ne n)) h0'
  have hf'_orth : Pairwise fun m n ↦ h (f' m) (f' n) = 0 := fun {m n} hmn ↦ by
    dsimp only [f']; rw [h.op_smul_left, h.op_smul_right, tf.orth hmn, zero_mul, mul_zero]
  have hf'_self : ∀ n, h (f' n) (f' n) = (2 * (d n)⁻¹) ^ 2 := fun n ↦ by
    dsimp only [f']; rw [h.op_smul_left, h.op_smul_right, tf.one n, one_mul, star_mul,
      star_inv₀, hd_sa n, star_ofNat, (Commute.ofNat_left 2 ((d n)⁻¹)).symm.eq, sq]
  have hgf'_orth : ∀ m n, h (g m) (f' n) = 0 := fun m n ↦ by
    have hfn1 := hF0_row1 (tf.mem n)
    dsimp only [g, f']; rw [h.op_smul_right, h.add_left,
      (s.row_perp (by decide : 0 ≠ 1) (hv_mem m)) _ hfn1,
      (s.row_perp (by omega : m + 2 ≠ 1) (hy_mem m)) _ hfn1, add_zero, zero_mul]
  have hF'_eq : ClosedSubspace.closure h hom.isAnisotropic (Set.range f') = tf.space := by
    apply le_antisymm
    · exact ClosedSubspace.closure_le_iff.mpr fun _ ⟨n, heq⟩ ↦
        heq ▸ tf.space.toSubmodule.smul_mem _ (tf.mem n)
    · refine ClosedSubspace.closure_le_iff.mpr fun _ ⟨n, heq⟩ ↦ heq ▸ ?_
      have hfn : tf.e n = op ((2 * (d n)⁻¹)⁻¹) • f' n := by
        dsimp only [f']; rw [smul_smul, ← op_mul,
          mul_inv_cancel₀ (mul_ne_zero h2ne (inv_ne_zero (hd_ne n))), op_one, one_smul]
      rw [hfn]
      exact (ClosedSubspace.closure h hom.isAnisotropic (Set.range f')).toSubmodule.smul_mem _
        (ClosedSubspace.subset_closure _ ⟨n, rfl⟩)
  let G := ClosedSubspace.closure h hom.isAnisotropic (Set.range g)
  have hG_E : G ≤ s.space := ClosedSubspace.closure_le_iff.mpr fun _ ⟨n, heq⟩ ↦ heq ▸ hg_E n
  let Ψ := swapIsometry hom h2ne g f' hg_ne hf'_ne hg_orth hf'_orth hgf'_orth
    (fun n ↦ (hg_self n).trans (hf'_self n).symm)
  let p : H := hom.orthoProj G (r0.e 0); have hp_G : p ∈ G := hom.orthoProj_mem G (r0.e 0)
  let wf' : H := (Ψ.val ⟨p, hp_G⟩).val; let x : H := op (4 : K) • wf'
  refine ⟨x, tf.space.toSubmodule.smul_mem (op 4) (hF'_eq ▸ (Ψ.val ⟨p, hp_G⟩).property),
    fun n ↦ ?_, ?_⟩
  · have hfn_sc : tf.e n = op (half * d n) • f' n := by
      dsimp only [f']; rw [smul_smul, ← op_mul, show (2 * (d n)⁻¹) * (half * d n) = 1 by
        dsimp only [half]; rw [← mul_assoc, (Commute.ofNat_left 2 ((d n)⁻¹)).eq,
          mul_assoc ((d n)⁻¹), mul_inv_cancel₀ h2ne, mul_one, inv_mul_cancel₀ (hd_ne n)],
        op_one, one_smul]
    have hgp : h (g n) p = 1 := by
      rw [← hom.orthoProj_self_adjoint G,
        hom.orthoProj_apply_of_mem G (ClosedSubspace.subset_closure _ ⟨n, rfl⟩)]
      dsimp only [g]; rw [h.add_left, hv_r0 n,
        (s.row_perp (by omega : n + 2 ≠ 0) (hy_mem n)) (r0.e 0) (r0.mem 0), add_zero]
    have hf'w : h (f' n) wf' = 1 := by
      dsimp only [wf']; rw [← Ψ.property.2 n, Ψ.property.1]; exact hgp
    dsimp only [x]; rw [hfn_sc, h.op_smul_left, h.op_smul_right, hf'w, one_mul, star_mul, hd_sa n,
      hhalf_sa, (hhalf_comm (d n)).symm.eq]
    dsimp only [d]; rw [← mul_assoc half half (c n), mul_assoc (half * half) (c n) 4,
      (Commute.ofNat_right (c n) 4).eq, ← mul_assoc (half * half) 4 (c n),
      show half * half * 4 = 1 by
        dsimp only [half]; rw [show (4 : K) = 2 * 2 by norm_num, mul_assoc (2 : K)⁻¹,
          ← mul_assoc (2 : K)⁻¹ 2 2, inv_mul_cancel₀ h2ne, one_mul, inv_mul_cancel₀ h2ne], one_mul]
  · have h1_pp : 1 - h p p ∈ s.cone := by
      refine ⟨r0.e 0 - p, s.space.toSubmodule.sub_mem (s.row_le 0 (r0.mem 0)) (hG_E hp_G), ?_⟩
      have hpo := (apply_eq_zero_comm h).mp (hom.sub_orthoProj_mem_compl G (r0.e 0) p hp_G)
      have h1 : h (r0.e 0) (r0.e 0) = h p p + h (r0.e 0 - p) (r0.e 0 - p) := by
        conv_lhs => rw [← add_sub_cancel p (r0.e 0)]
        rw [h.add_left, h.add_right, h.add_right, hpo, (apply_eq_zero_comm h).mp hpo,
          add_zero, zero_add]
      rw [r0.one 0] at h1; exact eq_sub_of_add_eq' h1.symm
    have hxx : h x x = (16 : ℕ) * h p p := by
      dsimp only [x, wf']; rw [h.op_smul_left, h.op_smul_right, star_ofNat,
        Ψ.property.1 ⟨p, hp_G⟩ ⟨p, hp_G⟩,
        (Commute.ofNat_right (h p p) 4).eq, ← mul_assoc]; norm_num
    rw [show (16 : K) - h x x = (16 : ℕ) * (1 - h p p) by rw [hxx, mul_sub, mul_one]; norm_num]
    exact s.nat_mul 16 h1_pp

/-- **Orthomodular Riesz–Fischer theorem**: for any `h`-orthonormal sequence `e : ℕ → H` in an
orthomodular space `(K, H, h)` and any pairwise commuting sequence `c : ℕ → K` of self-adjoint
scalars whose finite square sums satisfy `1 - ∑ j ∈ Finset.range N, c j ^ 2 ∈ P`, there exists a
unique vector `x ∈ {e_n}⊥⊥` with `h (e n) x = c n` for all `n : ℕ`; moreover `16 - h x x ∈ P` and
`h x x - ∑ j ∈ Finset.range N, c j ^ 2 ∈ P` for all `N : ℕ`. -/
theorem exists_rieszFischer_of_cone_bounded {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (e : ℕ → H)
    (he_orth : Pairwise fun i j ↦ h (e i) (e j) = 0) (he_one : ∀ i, h (e i) (e i) = 1)
    (c : ℕ → K) (hc_sa : ∀ n, star (c n) = c n) (hc_comm : ∀ m n, c m * c n = c n * c m)
    (hc_bdd : ∀ N, 1 - ∑ j ∈ Finset.range N, c j ^ 2 ∈
      {a : K | ∃ z ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e), h z z = a}) :
    (let E := ClosedSubspace.closure h hom.isAnisotropic (Set.range e)
    let P : Set K := {a : K | ∃ z ∈ E, h z z = a}
    ∃ x ∈ E, (∀ n, h (e n) x = c n) ∧ (∀ y ∈ E, (∀ n, h (e n) y = c n) → y = x) ∧
      16 - h x x ∈ P ∧ ∀ N, h x x - ∑ j ∈ Finset.range N, c j ^ 2 ∈ P) := by
  classical
  let s : OrthonormalSeq hom := ⟨e, he_orth, he_one⟩
  suffices hex : ∃ x ∈ s.space, (∀ n, h (s.e n) x = c n) ∧ 16 - h x x ∈ s.cone by
    obtain ⟨x, hxE, hxc, hx16⟩ := hex
    refine ⟨x, hxE, hxc,
      fun y hyE hyc ↦ eq_of_mem_closure_of_forall_eq hyE hxE ?_, hx16, fun N ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩; rw [hyc n, hxc n]
    · obtain ⟨hremE, _, hxx⟩ := ortho_partial_sum_decomp s c hc_sa hxE hxc N
      exact ⟨_, hremE, by rw [hxx, add_sub_cancel_left]⟩
  by_cases hfin : {n : ℕ | c n ≠ 0}.Finite
  · let M : ℕ := hfin.toFinset.sup id + 1
    have hc_z : ∀ n, M ≤ n → c n = 0 := fun n hn ↦ by
      by_contra hcne
      have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hcne)
      change hfin.toFinset.sup id + 1 ≤ n at hn; omega
    let x : H := ∑ j ∈ Finset.range M, op (c j) • s.e j
    have hxE : x ∈ s.space :=
      s.space.toSubmodule.sum_mem fun j _ ↦ s.space.toSubmodule.smul_mem _ (s.mem j)
    have hxc : ∀ n, h (s.e n) x = c n := fun n ↦ by
      dsimp only [x]; rw [h.sum_right]; by_cases hnM : n < M
      · rw [Finset.sum_eq_single n
          (fun j _ hjn ↦ by rw [h.op_smul_right, s.orth hjn.symm, zero_mul])
          (fun hmem ↦ (hmem (Finset.mem_range.mpr hnM)).elim), h.op_smul_right, s.one n, one_mul]
      · rw [hc_z n (by omega)]; exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [h.op_smul_right, s.orth (by omega), zero_mul]
    have hxx : h x x = ∑ j ∈ Finset.range M, c j ^ 2 := by
      dsimp only [x]; rw [h.sum_left]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [h.op_smul_left, hxc j, hc_sa j, sq]
    refine ⟨x, hxE, hxc, ?_⟩
    rw [show (16 : K) - h x x = (15 : ℕ) * (1 : K) + (1 - ∑ j ∈ Finset.range M, c j ^ 2) by
      rw [show (16 : K) = (15 : ℕ) * (1 : K) + 1 by norm_num, hxx]; abel]
    exact s.add (s.nat_mul 15 s.one_mem) (hc_bdd M)
  · have hinf : {n : ℕ | c n ≠ 0}.Infinite := hfin
    let k : ℕ → ℕ := Nat.rec (Nat.find hinf.nonempty)
      (fun _ prev ↦ Nat.find ((hinf.sdiff (Finset.range (prev + 1)).finite_toSet).nonempty))
    have hk_succ : ∀ m, c (k (m + 1)) ≠ 0 ∧ k m < k (m + 1) := fun m ↦ by
      have hsp := Nat.find_spec ((hinf.sdiff (Finset.range (k m + 1)).finite_toSet).nonempty)
      have hnot : k (m + 1) ∉ Finset.range (k m + 1) := hsp.2
      rw [Finset.mem_range] at hnot; exact ⟨hsp.1, by omega⟩
    have hk_ne : ∀ m, c (k m) ≠ 0 := fun m ↦ by
      cases m with | zero => exact Nat.find_spec hinf.nonempty | succ m => exact (hk_succ m).1
    have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun m ↦ (hk_succ m).2
    have hk_surj : ∀ n, c n ≠ 0 → ∃ m, k m = n := fun n hcn ↦ by
      by_contra hno; push Not at hno
      let S_le := (Finset.range (n + 1)).filter (fun m ↦ k m ≤ n)
      have h0_mem : 0 ∈ S_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.find_min' hinf.nonempty hcn⟩
      let m := S_le.max' ⟨0, h0_mem⟩
      have hkm_lt : k m < n :=
        lt_of_le_of_ne (Finset.mem_filter.mp (Finset.max'_mem S_le ⟨0, h0_mem⟩)).2 (hno m)
      have hkn_le : k (m + 1) ≤ n :=
        Nat.find_min' ((hinf.sdiff (Finset.range (k m + 1)).finite_toSet).nonempty)
          ⟨hcn, fun hmem ↦ by rw [Finset.mem_coe, Finset.mem_range] at hmem; omega⟩
      have hm1_le : m + 1 ≤ n := (hk_strict.id_le (m + 1)).trans hkn_le
      have hm_ge : m + 1 ≤ m := Finset.le_max' S_le (m + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkn_le⟩)
      omega
    have hc'_bdd : ∀ M, 1 - ∑ m ∈ Finset.range M, c (k m) ^ 2 ∈ s.cone := fun M ↦ by
      cases M with
      | zero => simpa using s.one_mem
      | succ M =>
        have hsum_eq : ∑ m ∈ Finset.range (M + 1), c (k m) ^ 2 =
            ∑ j ∈ Finset.range (k M + 1), c j ^ 2 := by
          rw [← Finset.sum_image (f := fun j ↦ c j ^ 2) hk_strict.injective.injOn]
          refine Finset.sum_subset (fun _ hj ↦ ?_) (fun j hj hjnot ↦ ?_)
          · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_range] at hm ⊢; exact Nat.lt_succ_of_le (hk_strict.monotone (by omega))
          · by_cases hcj : c j = 0; · rw [hcj, sq, mul_zero]
            · obtain ⟨m, rfl⟩ := hk_surj j hcj; rw [Finset.mem_range] at hj
              have hm_le : m ≤ M := by by_contra hgt; have := hk_strict (by omega : M < m); omega
              exact (hjnot (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)).elim
        rw [hsum_eq]; exact hc_bdd (k M + 1)
    let tf : OrthonormalSeq hom := ⟨fun m ↦ (s.row 1).e (k m),
      fun {_ _} hij ↦ (s.row 1).orth (hk_strict.injective.ne hij), fun m ↦ (s.row 1).one (k m)⟩
    obtain ⟨xF, hxF_mem, hxF_pair, hxF_16⟩ := rieszFischer_core_nonzero s tf
      (by rintro _ ⟨m, rfl⟩; exact ⟨k m, rfl⟩) (fun m ↦ c (k m)) hk_ne (fun m ↦ hc_sa (k m))
      (fun m₁ m₂ ↦ hc_comm (k m₁) (k m₂)) hc'_bdd
    have hle_f' : tf.space ≤ (s.row 1).space :=
      ClosedSubspace.closure_le_iff.mpr (by rintro _ ⟨m, rfl⟩; exact (s.row 1).mem (k m))
    have hxF_all : ∀ n, h ((s.row 1).e n) xF = c n := fun n ↦ by
      by_cases hcn : c n = 0
      · rw [hcn]; exact (mem_closure_compl_iff.mpr <| by
          rintro _ ⟨m, rfl⟩; exact (s.row 1).orth fun hEq ↦ hk_ne m (hEq ▸ hcn)) xF hxF_mem
      · obtain ⟨m, rfl⟩ := hk_surj n hcn; exact hxF_pair m
    let Φ1 := s.rowIso 1; let x_sub := Φ1.val.symm ⟨xF, hle_f' hxF_mem⟩
    refine ⟨x_sub.val, x_sub.property, fun n ↦ ?_, ?_⟩
    · calc h (s.e n) x_sub.val = h (Φ1.val ⟨s.e n, s.mem n⟩).val (Φ1.val x_sub).val :=
            (Φ1.property.1 ⟨s.e n, s.mem n⟩ x_sub).symm
        _ = c n := by rw [Φ1.property.2 n, Φ1.val.apply_symm_apply, hxF_all n]
    · rwa [← Φ1.property.1 x_sub x_sub, Φ1.val.apply_symm_apply]


private lemma rieszFischer_tail_bound_aux {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s tf : OrthonormalSeq hom)
    (hf_le : tf.space ≤ s.space) (hP_eq : tf.cone = s.cone)
    (c : ℕ → K) (hc_sa : ∀ n, star (c n) = c n) (hc_comm : ∀ m n, c m * c n = c n * c m)
    {x : H} (hxF : x ∈ tf.space) (hxc : ∀ n, h (tf.e n) x = c n) (M : ℕ) {δ : ℚ} (hδ : 0 < δ)
    (htail : ∀ N, ((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico M N, c j ^ 2 ∈ s.cone) :
    let rem := x - ∑ j ∈ Finset.range M, op (c j) • tf.e j
    rem ∈ tf.space ∧ h x x = (∑ j ∈ Finset.range M, c j ^ 2) + h rem rem ∧
      h rem rem ∈ s.cone ∧ ((16 * δ ^ 2 : ℚ) : K) - h rem rem ∈ s.cone := by
  let _ : CharZero K := s.charZero
  obtain ⟨hrem_F, hf_rem, hxx⟩ := ortho_partial_sum_decomp tf c hc_sa hxF hxc M
  let rem : H := x - ∑ j ∈ Finset.range M, op (c j) • tf.e j
  let c0 : ℕ → K := fun n ↦ if n < M then 0 else c n
  let c' : ℕ → K := fun n ↦ ((δ⁻¹ : ℚ) : K) * c0 n
  have hc'_sa : ∀ n, star (c' n) = c' n := fun n ↦ by
    dsimp only [c', c0]; rw [star_mul, star_ratCast, (Rat.commute_cast _ δ⁻¹).eq]
    congr 1; split_ifs; · exact star_zero _
    · exact hc_sa n
  have hc'_comm : ∀ m n, c' m * c' n = c' n * c' m := fun m n ↦ by
    have hc0 : Commute (c0 m) (c0 n) := by
      dsimp only [c0]; split_ifs
      · exact Commute.zero_left 0
      · exact Commute.zero_left _
      · exact Commute.zero_right _
      · exact hc_comm m n
    exact (((Rat.commute_cast _ δ⁻¹).symm.mul_right (Rat.commute_cast _ δ⁻¹).symm).mul_left
      ((Rat.commute_cast _ δ⁻¹).mul_right hc0)).eq
  have hc'_bdd : ∀ N, 1 - ∑ j ∈ Finset.range N, c' j ^ 2 ∈ tf.cone := fun N ↦ by
    rw [hP_eq]
    have hsum_le : ∑ j ∈ Finset.range N, c' j ^ 2 =
        (((δ⁻¹ ^ 2 : ℚ) : K)) * ∑ j ∈ Finset.Ico M N, c j ^ 2 := by
      by_cases hMN : M ≤ N
      · rw [← Finset.sum_range_add_sum_Ico _ hMN, show ∑ j ∈ Finset.range M, c' j ^ 2 = 0 from
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj; dsimp only [c', c0]; split_ifs
            rw [mul_zero, sq, mul_zero],
          zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjM : ¬ j < M := by rw [Finset.mem_Ico] at hj; omega
        dsimp only [c', c0]; split_ifs
        rw [sq, mul_assoc (((δ⁻¹ : ℚ) : K)), ← mul_assoc (c j),
          (Rat.commute_cast (c j) δ⁻¹).eq, mul_assoc (((δ⁻¹ : ℚ) : K)) (c j) (c j),
          ← mul_assoc (((δ⁻¹ : ℚ) : K)), ← Rat.cast_mul, ← sq δ⁻¹, ← sq (c j)]
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; have hjM : j < M := by omega
          dsimp only [c', c0]; split_ifs; rw [mul_zero, sq, mul_zero]
    have h1_rat : (((δ⁻¹ ^ 2 : ℚ) : K)) * (((δ ^ 2 : ℚ) : K)) = 1 := by
      norm_cast; field_simp [hδ.ne']
    rw [show 1 - ∑ j ∈ Finset.range N, c' j ^ 2 =
        ((δ⁻¹ ^ 2 : ℚ) : K) * (((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico M N, c j ^ 2) by
      rw [hsum_le, mul_sub, h1_rat]]
    exact s.rat_mul (sq_nonneg _) (htail N)
  obtain ⟨y, _, _, hy_uniq, hy16, _⟩ :=
    exists_rieszFischer_of_cone_bounded hom tf.e tf.orth tf.one c' hc'_sa hc'_comm hc'_bdd
  have hrem_sc : op (((δ⁻¹ : ℚ) : K)) • rem = y :=
    hy_uniq _ (tf.space.toSubmodule.smul_mem _ hrem_F) fun n ↦ by
      rw [h.op_smul_right, hf_rem n, (Rat.commute_cast _ δ⁻¹).eq]
  have hyy : h y y = (((δ⁻¹ ^ 2 : ℚ) : K)) * h rem rem := by
    rw [← hrem_sc, h.op_smul_left, h.op_smul_right, star_ratCast,
      (Rat.commute_cast (h rem rem) δ⁻¹).eq, ← mul_assoc, ← Rat.cast_mul, ← sq]
  refine ⟨hrem_F, hxx, ⟨rem, hf_le hrem_F, rfl⟩, ?_⟩
  have h16_rat : ((16 * δ ^ 2 : ℚ) : K) = ((δ ^ 2 : ℚ) : K) * 16 := by
    rw [show (16 : K) = ((16 : ℚ) : K) by norm_num]; norm_cast; ring
  have h1_rat : ((δ ^ 2 : ℚ) : K) * (((δ⁻¹ ^ 2 : ℚ) : K)) = 1 := by norm_cast; field_simp [hδ.ne']
  rw [show ((16 * δ ^ 2 : ℚ) : K) - h rem rem = ((δ ^ 2 : ℚ) : K) * (16 - h y y) by
    rw [hyy, mul_sub, ← mul_assoc, h1_rat, one_mul, h16_rat]]
  exact s.rat_mul (sq_nonneg _) (hP_eq ▸ hy16)


/-- **Orthomodular Riesz–Fischer tail bound**: if `x ∈ {e_n}⊥⊥` has pairings `h (e n) x = c n` for
a pairwise commuting self-adjoint sequence `c : ℕ → K` whose tail square sums beyond `M` are
bounded in `P` by `δ ^ 2` (`0 < δ` in `ℚ`), then `rem = x - ∑ j ∈ Finset.range M, op (c j) • e j`
lies in `{e_n}⊥⊥` and satisfies `((16 * δ ^ 2 : ℚ) : K) - h rem rem ∈ P`. -/
theorem rieszFischer_tail_bound {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (e : ℕ → H)
    (he_orth : Pairwise fun i j ↦ h (e i) (e j) = 0) (he_one : ∀ i, h (e i) (e i) = 1)
    (c : ℕ → K) (hc_sa : ∀ n, star (c n) = c n) (hc_comm : ∀ m n, c m * c n = c n * c m)
    {x : H} (hxE : x ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e))
    (hxc : ∀ n, h (e n) x = c n) (M : ℕ) {δ : ℚ} (hδ : 0 < δ)
    (htail : ∀ N, ((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico M N, c j ^ 2 ∈
      {a : K | ∃ z ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e), h z z = a}) :
    (let E := ClosedSubspace.closure h hom.isAnisotropic (Set.range e)
    let P : Set K := {a : K | ∃ z ∈ E, h z z = a}
    let rem := x - ∑ j ∈ Finset.range M, op (c j) • e j
    rem ∈ E ∧ h x x = (∑ j ∈ Finset.range M, c j ^ 2) + h rem rem ∧
      h rem rem ∈ P ∧ ((16 * δ ^ 2 : ℚ) : K) - h rem rem ∈ P) :=
  let s : OrthonormalSeq hom := ⟨e, he_orth, he_one⟩
  rieszFischer_tail_bound_aux s s le_rfl rfl c hc_sa hc_comm hxE hxc M hδ htail

private lemma gram_schmidt_cone_bound_row1 {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} {hom : IsOrthomodular h} (s : OrthonormalSeq hom) {u₁ u₂ : H}
    (hu₁ : u₁ ∈ (s.row 1).space) (hu₂ : u₂ ∈ (s.row 1).space) {r : ℚ} (hr : 0 < r)
    (hb₁ : (r : K) - h u₁ u₁ ∈ s.cone) (hb₂ : (r : K) - h u₂ u₂ ∈ s.cone) :
    ((r ^ 2 : ℚ) : K) - star (h u₁ u₂) * h u₁ u₂ ∈ s.cone := by
  let _ : CharZero K := s.charZero
  obtain ⟨z_pad, hz_E, hz_eq⟩ := hb₁
  let Φ2 := s.rowIso 2; let w_pad : H := (Φ2.val ⟨z_pad, hz_E⟩).val; let u' : H := u₁ + w_pad
  have hu'_E : u' ∈ s.space :=
    s.space.toSubmodule.add_mem (s.row_le 1 hu₁) (s.row_le 2 (Φ2.val _).property)
  have hu₁_w := (s.row_perp (by decide : 1 ≠ 2) hu₁) w_pad (Φ2.val _).property
  have hu'_self : h u' u' = (r : K) := by
    dsimp only [u']; rw [h.add_left, h.add_right, h.add_right, hu₁_w,
      (apply_eq_zero_comm h).mp hu₁_w, add_zero, zero_add, Φ2.property.1, hz_eq, add_sub_cancel]
  have hu'_u₂ : h u' u₂ = h u₁ u₂ := by
    dsimp only [u']
    rw [h.add_left, (s.row_perp (by decide : 2 ≠ 1) (Φ2.val _).property) u₂ hu₂, add_zero]
  let z₁ : K := h u₁ u₂; let c_proj : K := ((r⁻¹ : ℚ) : K) * z₁; let v' : H := u₂ - op c_proj • u'
  have hv'_E : v' ∈ s.space :=
    s.space.toSubmodule.sub_mem (s.row_le 1 hu₂) (s.space.toSubmodule.smul_mem _ hu'_E)
  have h1r : (r : K) * ((r⁻¹ : ℚ) : K) = 1 := by norm_cast; field_simp [hr.ne']
  have hu'_v' : h u' v' = 0 := by
    dsimp only [v', c_proj]
    rw [h.sub_right, h.op_smul_right, hu'_u₂, hu'_self, ← mul_assoc, h1r, one_mul, sub_self]
  have hpyth : h u₂ u₂ = h v' v' + ((r⁻¹ : ℚ) : K) * (star z₁ * z₁) := by
    conv_lhs => rw [← sub_add_cancel u₂ (op c_proj • u')]
    have ho1 : h v' (op c_proj • u') = 0 := by
      rw [h.op_smul_right, (apply_eq_zero_comm h).mp hu'_v', zero_mul]
    rw [h.add_left, h.add_right, h.add_right, ho1, (apply_eq_zero_comm h).mp ho1, add_zero,
      zero_add, h.op_smul_left, h.op_smul_right, hu'_self]
    congr 1; dsimp only [c_proj]
    rw [star_mul, star_ratCast, mul_assoc (star z₁), ← mul_assoc (((r⁻¹ : ℚ) : K)),
      (Rat.commute_cast (r : K) r⁻¹).symm.eq, h1r, one_mul,
      ← mul_assoc, (Rat.commute_cast (star z₁) r⁻¹).eq, mul_assoc]
  have hsum := s.add hb₂ ⟨v', hv'_E, rfl⟩
  rw [show ((r : K) - h u₂ u₂) + h v' v' = (r : K) - ((r⁻¹ : ℚ) : K) * (star z₁ * z₁) by
    rw [hpyth]; abel] at hsum
  have hmul := s.rat_mul hr.le hsum
  rwa [mul_sub, show (r : K) * (r : K) = ((r ^ 2 : ℚ) : K) by rw [← Rat.cast_mul, ← sq],
    ← mul_assoc, h1r, one_mul] at hmul

/-- **Orthomodular cone Cauchy–Schwarz bound**: for an `h`-orthonormal sequence `e : ℕ → H`, any
vectors `u₁, u₂ ∈ {e_n}⊥⊥`, and `0 < r` in `ℚ` such that `(r : K) - h u₁ u₁ ∈ P` and
`(r : K) - h u₂ u₂ ∈ P`, we have `((r ^ 2 : ℚ) : K) - star (h u₁ u₂) * h u₁ u₂ ∈ P`. -/
theorem gram_schmidt_cone_bound {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (e : ℕ → H)
    (he_orth : Pairwise fun i j ↦ h (e i) (e j) = 0) (he_one : ∀ i, h (e i) (e i) = 1)
    {u₁ u₂ : H} (hu₁ : u₁ ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e))
    (hu₂ : u₂ ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e)) {r : ℚ} (hr : 0 < r)
    (hb₁ : (r : K) - h u₁ u₁ ∈
      {a : K | ∃ z ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e), h z z = a})
    (hb₂ : (r : K) - h u₂ u₂ ∈
      {a : K | ∃ z ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e), h z z = a}) :
    ((r ^ 2 : ℚ) : K) - star (h u₁ u₂) * h u₁ u₂ ∈
      {a : K | ∃ z ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e), h z z = a} := by
  let s : OrthonormalSeq hom := ⟨e, he_orth, he_one⟩
  let Φ1 := s.rowIso 1
  have hb₁' : (r : K) - h (Φ1.val ⟨u₁, hu₁⟩).val (Φ1.val ⟨u₁, hu₁⟩).val ∈ s.cone := by
    rwa [Φ1.property.1 ⟨u₁, hu₁⟩ ⟨u₁, hu₁⟩]
  have hb₂' : (r : K) - h (Φ1.val ⟨u₂, hu₂⟩).val (Φ1.val ⟨u₂, hu₂⟩).val ∈ s.cone := by
    rwa [Φ1.property.1 ⟨u₂, hu₂⟩ ⟨u₂, hu₂⟩]
  have hgs := gram_schmidt_cone_bound_row1 s
    (Φ1.val ⟨u₁, hu₁⟩).property (Φ1.val ⟨u₂, hu₂⟩).property hr hb₁' hb₂'
  rwa [Φ1.property.1 ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩] at hgs

end RieszFischer

end PaperLib.OrthomodularSpace
