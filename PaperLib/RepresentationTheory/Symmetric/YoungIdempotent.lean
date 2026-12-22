module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
public import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Dimension

import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RepresentationTheory.Symmetric.Specht.SmallDegrees

/-!
# Central Idempotents, Wedderburn Decomposition, and Young Symmetrizer Factorization

Central character elements, primitive central idempotents, minimal Specht left ideals,
standard-tableau Wedderburn decomposition, subtableau Young-symmetrizer factorization, iterated
branching orthogonality, and square-partition Specht degree bounds over characteristic-zero fields.

## Main declarations

* `YoungDiagram.MemHook`, `Nat.Partition.MemHook`, `Nat.Partition.rectangle`,
  `Nat.Partition.square`, `YoungDiagram.hookLength_rectangle_le`,
  `YoungDiagram.not_memHook_iff_rectangle_le`.
* `TauCeti.YoungTableau.single_mul_youngSymmetrizerOver_mul_single_inv`,
  `TauCeti.YoungTableau.youngSymmetrizerOver_mul_eq_zero_of_rowMeetsColumnTwice`.
* `RepresentationTheory.Symmetric`: `centralCharElement`, `centralIdempotent`, `spechtIdealOver`,
  `isotypicIdeal`, `domCongrIdeal`, `centralIdempotent_mul_youngSymmetrizerOver`,
  `iSupIndep_spechtIdealOver`, `iSup_spechtIdealOver_eq_span_centralIdempotent`,
  `iSupIndep_isotypicIdeal`, `iSup_isotypicIdeal_eq_top`, `finrank_spechtIdealOver`,
  `exists_youngSymmetrizerOver_partition_eq_mul_mapDomain_mul`,
  `centralIdempotent_mul_mapDomain_centralIdempotent_eq_zero`,
  `centralCharElement_mul_mapDomain_centralCharElement_eq_zero`,
  `real_pow_lt_finrank_spechtModule_square`, `exists_pow_lt_finrank_spechtModule_square`.
* `TauCeti.StandardYoungTableau.RowIndexLt`,
  `TauCeti.StandardYoungTableau.youngSymmetrizerOver_mul_eq_zero_of_rowIndexLt`.
* `Equiv.Perm.embedOfEmbedding`, `Equiv.Perm.exists_conj_embedOfEmbedding`,
  `TauCeti.YoungTableau.exists_youngSymmetrizer_eq_mul_mapDomain_mul`.
-/

public section

open scoped BigOperators
/-! ### Hook Regions, Rectangular Partitions, and Square Partitions -/

namespace YoungDiagram
/-- Hook-region membership predicate $H(d, l)$ for a Young diagram $D$: `(d, l) ∉ D`. -/
@[expose] def MemHook (d l : ℕ) (D : YoungDiagram) : Prop := (d, l) ∉ D
/-- Definitional unfolding of `YoungDiagram.MemHook`. -/
theorem memHook_def (d l : ℕ) (D : YoungDiagram) : D.MemHook d l = ((d, l) ∉ D) := (rfl)
@[simp, grind =]
theorem memHook_iff {d l : ℕ} {D : YoungDiagram} : D.MemHook d l ↔ (d, l) ∉ D := Iff.rfl
/-- `D.MemHook d l` holds iff row `d` of `D` has length at most `l`. -/
theorem memHook_iff_rowLen_le {d l : ℕ} {D : YoungDiagram} :
    D.MemHook d l ↔ D.rowLen d ≤ l := by rw [memHook_iff, mem_iff_lt_rowLen, not_lt]
/-- Anti-monotonicity of hook membership: $D_1 \le D_2$ and $D_2 \in H(d, l)$ imply
$D_1 \in H(d, l)$. -/
theorem MemHook.mono {d l : ℕ} {D₁ D₂ : YoungDiagram} (hD : D₁ ≤ D₂) (h : D₂.MemHook d l) :
    D₁.MemHook d l := fun hc ↦ h (hD hc)
/-- Every cell $x \in \mathrm{rect}(r, c)$ has hook length at most $r + c$. -/
theorem hookLength_rectangle_le {r c : ℕ} {x : ℕ × ℕ} (hx : x ∈ rect r c) :
    (rect r c).hookLength x ≤ r + c := by
  have ⟨hi, hj⟩ := mem_rect.mp hx
  rw [hookLength_rect hx]
  omega
/-- A Young diagram $D$ avoids $H(d, l)$ iff $D$ contains the $(d + 1) \times (l + 1)$ rectangle. -/
theorem not_memHook_iff_rectangle_le {d l : ℕ} {D : YoungDiagram} :
    ¬ D.MemHook d l ↔ rect (d + 1) (l + 1) ≤ D := by
  rw [memHook_iff, not_not]
  refine ⟨fun h ⟨i, j⟩ hx ↦ ?_,
    fun h ↦ h (mem_rect.mpr ⟨Nat.lt_succ_self d, Nat.lt_succ_self l⟩)⟩
  obtain ⟨hi, hj⟩ := mem_rect.mp hx
  exact D.up_left_mem (Nat.lt_succ_iff.mp hi) (Nat.lt_succ_iff.mp hj) h
end YoungDiagram

namespace Nat.Partition
/-- Hook-region membership predicate $H(d, l)$ for a partition $\mu \vdash n$. -/
@[expose] def MemHook (d l : ℕ) {n : ℕ} (μ : n.Partition) : Prop :=
  (YoungDiagram.ofPartition μ).MemHook d l
/-- Definitional unfolding of `Nat.Partition.MemHook`. -/
theorem memHook_def (d l : ℕ) {n : ℕ} (μ : n.Partition) :
    μ.MemHook d l = (YoungDiagram.ofPartition μ).MemHook d l := (rfl)
@[simp, grind =]
theorem memHook_iff {d l n : ℕ} {μ : n.Partition} :
    μ.MemHook d l ↔ (d, l) ∉ YoungDiagram.ofPartition μ := Iff.rfl
/-- `μ.MemHook d l` holds iff row `d` of `YoungDiagram.ofPartition μ` has length at most `l`. -/
theorem memHook_iff_rowLen_le {d l n : ℕ} {μ : n.Partition} :
    μ.MemHook d l ↔ (YoungDiagram.ofPartition μ).rowLen d ≤ l := YoungDiagram.memHook_iff_rowLen_le
/-- A partition $\mu$ avoids $H(d, l)$ iff $D(\mu)$ contains `rect (d + 1) (l + 1)`. -/
theorem not_memHook_iff_rectangle_le {d l n : ℕ} {μ : n.Partition} :
    ¬ μ.MemHook d l ↔ YoungDiagram.rect (d + 1) (l + 1) ≤ YoungDiagram.ofPartition μ :=
  YoungDiagram.not_memHook_iff_rectangle_le
/-- The $r \times c$ rectangular partition $(c^r) \vdash r c$. -/
def rectangle (r c : ℕ) : (r * c).Partition :=
  (YoungDiagram.rect r c).toPartition (YoungDiagram.card_rect r c)
/-- Definitional unfolding of `Nat.Partition.rectangle`. -/
theorem rectangle_def (r c : ℕ) :
    rectangle r c = (YoungDiagram.rect r c).toPartition (YoungDiagram.card_rect r c) :=
  (rfl)
@[simp, grind =]
theorem ofPartition_rectangle (r c : ℕ) : YoungDiagram.ofPartition (rectangle r c) =
    YoungDiagram.rect r c := by rw [rectangle_def, YoungDiagram.ofPartition_toPartition]
@[grind =]
theorem rowLen_rectangle (r c i : ℕ) :
    (YoungDiagram.ofPartition (rectangle r c)).rowLen i = if i < r then c else 0 := by
  rw [ofPartition_rectangle, YoungDiagram.rowLen_rect]
@[grind =]
theorem colLen_rectangle (r c j : ℕ) :
    (YoungDiagram.ofPartition (rectangle r c)).colLen j = if j < c then r else 0 := by
  rw [ofPartition_rectangle, YoungDiagram.colLen_rect]
/-- The $m \times m$ square partition $(m^m) \vdash m^2$. -/
def square (m : ℕ) : (m * m).Partition := rectangle m m
/-- Definitional unfolding of `Nat.Partition.square`. -/
theorem square_def (m : ℕ) : square m = rectangle m m := (rfl)
@[simp, grind =]
theorem ofPartition_square (m : ℕ) : YoungDiagram.ofPartition (square m) =
    YoungDiagram.rect m m := by rw [square_def, ofPartition_rectangle]
end Nat.Partition

/-! ### Conjugation of Row Symmetrizers, Column Antisymmetrizers, and Young Symmetrizers -/

namespace TauCeti.YoungTableau
/-- Conjugating the row symmetrizer $a_t$ by $\sigma$ yields $a_{\sigma t}$. -/
theorem single_mul_rowSymmetrizer_mul_single_inv {R : Type*} [CommRing R] {μ : YoungDiagram}
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    MonoidAlgebra.single σ 1 * rowSymmetrizer (R := R) t * MonoidAlgebra.single σ⁻¹ 1 =
      rowSymmetrizer (R := R) (relabel σ t) := (rowSymmetrizer_relabel σ t).symm
/-- Conjugating the column antisymmetrizer $b_t$ by $\sigma$ yields $b_{\sigma t}$. -/
theorem single_mul_columnAntisymmetrizer_mul_single_inv {R : Type*} [CommRing R] {μ : YoungDiagram}
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    MonoidAlgebra.single σ 1 * columnAntisymmetrizer (R := R) t * MonoidAlgebra.single σ⁻¹ 1 =
      columnAntisymmetrizer (R := R) (relabel σ t) := (columnAntisymmetrizer_relabel σ t).symm
/-- Conjugating the Young symmetrizer $c_t$ by $\sigma$ yields $c_{\sigma t}$. -/
theorem single_mul_youngSymmetrizer_mul_single_inv {R : Type*} [CommRing R] {μ : YoungDiagram}
    (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    MonoidAlgebra.single σ 1 * youngSymmetrizer (R := R) t * MonoidAlgebra.single σ⁻¹ 1 =
      youngSymmetrizer (R := R) (relabel σ t) := (youngSymmetrizer_relabel σ t).symm
/-- Conjugating $c_t \in k[S_{|\mu|}]$ by $\sigma$ yields $c_{\sigma t}$. -/
theorem single_mul_youngSymmetrizerOver_mul_single_inv (k : Type*) [Semiring k] [Algebra ℚ k]
    {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    MonoidAlgebra.single σ 1 * youngSymmetrizerOver k t * MonoidAlgebra.single σ⁻¹ 1 =
      youngSymmetrizerOver k (relabel σ t) := by
  rw [youngSymmetrizerOver_def, youngSymmetrizerOver_def, youngSymmetrizer_relabel, map_mul,
    map_mul, MonoidAlgebra.mapAlgHom_single, MonoidAlgebra.mapAlgHom_single, map_one]
/-- Under `RowMeetsColumnTwice t₁ t₂`, $b_{t_2} a_{t_1} = 0$ over $\mathbb{Q}$. -/
theorem columnAntisymmetrizer_mul_rowSymmetrizer_eq_zero_of_rowMeetsColumnTwice
    {μ : YoungDiagram} {t₁ t₂ : YoungTableau μ} (h : RowMeetsColumnTwice t₁ t₂) :
    columnAntisymmetrizer (R := ℚ) t₂ * rowSymmetrizer (R := ℚ) t₁ = 0 := by
  obtain ⟨x, y, hxy, hrow, hcol⟩ := (rowMeetsColumnTwice_def t₁ t₂).mp h
  have habs_r := mul_rowSymmetrizer_left (R := ℚ) t₁ ⟨Equiv.swap x y, swap_mem_rowSubgroup hrow⟩
  have habs_c := mul_columnAntisymmetrizer_right (R := ℚ) t₂
    ⟨Equiv.swap x y, swap_mem_colSubgroup hcol⟩
  have hsign : ((Equiv.Perm.sign (Equiv.swap x y) : ℤ) : ℚ) = -1 := by
    rw [Equiv.Perm.sign_swap hxy]; simp
  have hneg : columnAntisymmetrizer (R := ℚ) t₂ * rowSymmetrizer (R := ℚ) t₁ =
      -(columnAntisymmetrizer (R := ℚ) t₂ * rowSymmetrizer (R := ℚ) t₁) := by
    nth_rewrite 1 [← habs_r]; rw [← mul_assoc, habs_c, hsign, neg_one_smul, neg_mul]
  have h2 : (2 : ℚ) • (columnAntisymmetrizer (R := ℚ) t₂ * rowSymmetrizer (R := ℚ) t₁) = 0 := by
    rw [two_smul]; nth_rewrite 2 [hneg]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
/-- Under `RowMeetsColumnTwice t₁ t₂`, $c_{t_2} c_{t_1} = 0$ over $\mathbb{Q}$. -/
theorem youngSymmetrizer_mul_eq_zero_of_rowMeetsColumnTwice
    {μ : YoungDiagram} {t₁ t₂ : YoungTableau μ} (h : RowMeetsColumnTwice t₁ t₂) :
    youngSymmetrizer (R := ℚ) t₂ * youngSymmetrizer (R := ℚ) t₁ = 0 := by
  rw [youngSymmetrizer_def, youngSymmetrizer_def, mul_assoc (rowSymmetrizer t₂),
    ← mul_assoc (columnAntisymmetrizer t₂),
    columnAntisymmetrizer_mul_rowSymmetrizer_eq_zero_of_rowMeetsColumnTwice h, zero_mul, mul_zero]
/-- Under `RowMeetsColumnTwice t₁ t₂`, $c_{t_2} c_{t_1} = 0$ over a $\mathbb{Q}$-algebra $k$. -/
theorem youngSymmetrizerOver_mul_eq_zero_of_rowMeetsColumnTwice
    (k : Type*) [Semiring k] [Algebra ℚ k] {μ : YoungDiagram} {t₁ t₂ : YoungTableau μ}
    (h : RowMeetsColumnTwice t₁ t₂) :
    youngSymmetrizerOver k t₂ * youngSymmetrizerOver k t₁ = 0 := by
  rw [youngSymmetrizerOver_def, youngSymmetrizerOver_def, ← map_mul,
    youngSymmetrizer_mul_eq_zero_of_rowMeetsColumnTwice h, map_zero]
end TauCeti.YoungTableau

/-! ### Central Character Elements, Central Idempotents, Specht Ideals, and Wedderburn Splitting -/

namespace RepresentationTheory.Symmetric
open TauCeti
/-- Central character element $\omega_\mu = \sum_{\sigma \in S_n} \chi^\mu(\sigma)\, \sigma$. -/
noncomputable def centralCharElement (k : Type*) [Ring k] {n : ℕ}
    (μ : n.Partition) : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n), (spechtChar μ σ : k) • MonoidAlgebra.single σ 1
/-- Definitional unfolding of `RepresentationTheory.Symmetric.centralCharElement`. -/
theorem centralCharElement_def (k : Type*) [Ring k] {n : ℕ} (μ : n.Partition) :
    centralCharElement k μ =
      ∑ σ : Equiv.Perm (Fin n), (spechtChar μ σ : k) • MonoidAlgebra.single σ 1 := (rfl)
@[simp, grind =]
theorem centralCharElement_coeff (k : Type*) [Ring k] {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin n)) : (centralCharElement k μ).coeff σ = (spechtChar μ σ : k) := by
  rw [centralCharElement_def, MonoidAlgebra.coeff_sum, sum_apply]
  exact (Finset.sum_eq_single σ (fun b _ hb ↦ by simp [hb.symm])
    (fun h ↦ absurd (Finset.mem_univ σ) h)).trans (by simp)
@[simp]
theorem map_centralCharElement (k : Type*) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ k) (centralCharElement ℚ μ) =
      centralCharElement k μ := by
  ext σ; rw [MonoidAlgebra.coeff_mapAlgHom, centralCharElement_coeff, centralCharElement_coeff,
    Algebra.ofId_apply, map_intCast]
/-- Primitive central idempotent $e_\mu = \frac{f^\mu}{n!} \omega_\mu \in k[S_n]$ over a
field $k$. -/
noncomputable def centralIdempotent (k : Type*) [Field k] {n : ℕ}
    (μ : n.Partition) : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : k) / (n.factorial : k)) • centralCharElement k μ
/-- Definitional unfolding of `RepresentationTheory.Symmetric.centralIdempotent`. -/
theorem centralIdempotent_def (k : Type*) [Field k] {n : ℕ} (μ : n.Partition) :
    centralIdempotent k μ =
      ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : k) / (n.factorial : k)) •
        centralCharElement k μ := (rfl)
@[simp, grind =]
theorem centralIdempotent_coeff (k : Type*) [Field k] {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin n)) : (centralIdempotent k μ).coeff σ =
      ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : k) / (n.factorial : k)) *
        (spechtChar μ σ : k) := by
  rw [centralIdempotent_def, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, centralCharElement_coeff]
/-- Bridge identifying `TauCeti.centralIdempotent k μ` with
`TauCeti.spechtCentralIdempotent k μ`. -/
theorem centralIdempotent_eq_spechtCentralIdempotent (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (μ : n.Partition) : centralIdempotent k μ = spechtCentralIdempotent k μ := by
  rw [centralIdempotent_def, centralCharElement_def, spechtCentralIdempotent_def, map_div₀,
    map_natCast, map_natCast]
/-- `centralCharElement k μ` is a nonzero scalar multiple of `centralIdempotent k μ`. -/
theorem centralCharElement_eq_smul_centralIdempotent (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (μ : n.Partition) : centralCharElement k μ =
      ((n.factorial : k) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : k)) •
        centralIdempotent k μ := by
  have hf : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hn : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [centralIdempotent_def, smul_smul, show ((n.factorial : k) / _) * (_ / (n.factorial : k)) = 1
    by field_simp, one_smul]
/-- Centrality of `centralIdempotent k μ` in $k[S_n]$. -/
theorem centralIdempotent_comm (k : Type*) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition)
    (x : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    x * centralIdempotent k μ = centralIdempotent k μ * x := by
  rw [centralIdempotent_eq_spechtCentralIdempotent]
  exact Subalgebra.mem_center_iff.mp (spechtCentralIdempotent_mem_center k μ) x
/-- Centrality of `centralCharElement k μ` in $k[S_n]$. -/
theorem centralCharElement_comm (k : Type*) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition)
    (x : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    x * centralCharElement k μ = centralCharElement k μ * x := by
  rw [centralCharElement_eq_smul_centralIdempotent, mul_smul_comm, smul_mul_assoc,
    centralIdempotent_comm]
/-- Idempotence $e_\mu^2 = e_\mu$ in $k[S_n]$. -/
@[simp, grind =]
theorem centralIdempotent_mul_self (k : Type*) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition) :
    centralIdempotent k μ * centralIdempotent k μ = centralIdempotent k μ := by
  rw [centralIdempotent_eq_spechtCentralIdempotent,
    spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_left rfl]
/-- Pairwise orthogonality $e_\mu e_\nu = 0$ for $\mu \ne \nu$. -/
theorem centralIdempotent_mul_of_ne (k : Type*) [Field k] [CharZero k] {n : ℕ}
    {μ ν : n.Partition} (h : μ ≠ ν) :
    centralIdempotent k μ * centralIdempotent k ν = 0 := by
  rw [centralIdempotent_eq_spechtCentralIdempotent, centralIdempotent_eq_spechtCentralIdempotent,
    spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_right h]
/-- Resolution of the identity $\sum_{\mu \vdash n} e_\mu = 1$ in $k[S_n]$. -/
@[simp, grind =]
theorem sum_centralIdempotent_eq_one (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    ∑ μ : n.Partition, centralIdempotent k μ = 1 := by
  simp_rw [centralIdempotent_eq_spechtCentralIdempotent]; exact sum_spechtCentralIdempotent k n
private theorem spechtIdealRep_asAlgebraHom_coe {D : YoungDiagram} (t : YoungTableau D)
    (z : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) (x : YoungTableau.spechtIdeal t) :
    (((YoungTableau.spechtIdealRep t).ρ.asAlgebraHom z x : YoungTableau.spechtIdeal t) :
      MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) = z * (x : MonoidAlgebra ℚ _) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv => rw [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, hu, hv]
  | single g r =>
    rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℚ) by simp,
      map_smul, LinearMap.smul_apply, smul_mul_assoc, Representation.asAlgebraHom_single_one]
    exact congrArg (r • ·) (YoungTableau.spechtIdealRep_ρ_apply_coe t g x)
private theorem spechtCentralIdempotent_rat_mul_youngSymmetrizer {D : YoungDiagram}
    (μ : D.card.Partition) (t : YoungTableau D) :
    spechtCentralIdempotent ℚ μ * YoungTableau.youngSymmetrizer (R := ℚ) t =
      if μ = shapePartition D then YoungTableau.youngSymmetrizer (R := ℚ) t else 0 := by
  let ψ₁ : Representation.Equiv (spechtSubrepresentation (R := ℚ) D).toRepresentation
      ((spechtSubrepresentation (R := ℚ) D).toRepresentation.comp
        (finCongr rfl).permCongrHom.toMonoidHom) :=
    { toLinearEquiv := LinearEquiv.refl ℚ _
      isIntertwining' g := LinearMap.ext fun x ↦ by
        change ((spechtSubrepresentation (R := ℚ) D).toRepresentation g) x =
          ((spechtSubrepresentation (R := ℚ) D).toRepresentation
            ((finCongr rfl).permCongrHom.toMonoidHom g)) x
        rw [show (finCongr (rfl : D.card = D.card)).permCongrHom.toMonoidHom g = g by ext; rfl] }
  let ψ : (spechtSubrepresentation (R := ℚ) D).toRepresentation.Equiv
      (spechtModule (R := ℚ) (shapePartition D)).ρ :=
    ψ₁.trans (spechtSubrepresentationCongr (R := ℚ) (ofPartition_shapePartition D).symm rfl
      (YoungDiagram.card_ofPartition (shapePartition D)).symm)
  let θ := (YoungTableau.spechtIdealEquivSpechtSubrepresentation t).trans ψ
  let cSub : YoungTableau.spechtIdeal t :=
    ⟨YoungTableau.youngSymmetrizer (R := ℚ) t, YoungTableau.youngSymmetrizer_mem_spechtIdeal t⟩
  have hθ := θ.toIntertwiningMap.apply_asAlgebraHom (spechtCentralIdempotent ℚ μ) cSub
  rw [asAlgebraHom_spechtCentralIdempotent_spechtModule μ (shapePartition D)] at hθ
  have heval := congrArg Subtype.val (show (YoungTableau.spechtIdealRep t).ρ.asAlgebraHom
      (spechtCentralIdempotent ℚ μ) cSub = if μ = shapePartition D then cSub else 0 from by
    split_ifs with hμ
    · rw [ite_eq_left hμ, LinearMap.id_apply] at hθ; exact θ.injective hθ
    · rw [ite_eq_right hμ, LinearMap.zero_apply] at hθ
      exact θ.injective (hθ.trans (map_zero θ).symm))
  rw [spechtIdealRep_asAlgebraHom_coe] at heval; rw [heval]; split_ifs <;> rfl
/-- Left multiplication by $e_{\mathrm{shape}(D)}$ fixes any Young symmetrizer of shape $D$. -/
@[simp]
theorem centralIdempotent_shapePartition_mul_youngSymmetrizerOver
    (k : Type*) [Field k] [CharZero k] {D : YoungDiagram} (t : YoungTableau D) :
    centralIdempotent k (shapePartition D) * YoungTableau.youngSymmetrizerOver k t =
      YoungTableau.youngSymmetrizerOver k t := by
  have hQ := spechtCentralIdempotent_rat_mul_youngSymmetrizer (shapePartition D) t
  rw [ite_eq_left rfl] at hQ
  have hmap := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin D.card)) (Algebra.ofId ℚ k)) hQ
  rwa [map_mul, map_spechtCentralIdempotent, ← YoungTableau.youngSymmetrizerOver_def,
    ← centralIdempotent_eq_spechtCentralIdempotent] at hmap
/-- Left multiplication by $e_\mu$ annihilates any Young symmetrizer of a different shape:
$e_\mu c_t = 0$ when $\mu \ne \mathrm{shape}(D)$. -/
theorem centralIdempotent_mul_youngSymmetrizerOver_of_ne_shapePartition
    (k : Type*) [Field k] [CharZero k] {D : YoungDiagram} {μ : D.card.Partition}
    (h : μ ≠ shapePartition D) (t : YoungTableau D) :
    centralIdempotent k μ * YoungTableau.youngSymmetrizerOver k t = 0 := by
  have hQ := spechtCentralIdempotent_rat_mul_youngSymmetrizer μ t; rw [ite_eq_right h] at hQ
  have hmap := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin D.card)) (Algebra.ofId ℚ k)) hQ
  rwa [map_mul, map_spechtCentralIdempotent, map_zero, ← YoungTableau.youngSymmetrizerOver_def,
    ← centralIdempotent_eq_spechtCentralIdempotent] at hmap
private theorem domCongr_centralIdempotent_shapePartition (k : Type*) [Field k]
    {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
        (centralIdempotent k (shapePartition (YoungDiagram.ofPartition μ))) =
      centralIdempotent k μ := by
  ext σ
  have hchar : spechtChar (shapePartition (YoungDiagram.ofPartition μ))
      ((finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.symm σ) = spechtChar μ σ :=
    Int.cast_injective (α := ℚ) <| by
      rw [spechtChar_shapePartition, spechtChar_cast, character_spechtModule_apply]; rfl
  rw [MonoidAlgebra.coeff_domCongr, centralIdempotent_coeff, centralIdempotent_coeff,
    finrank_spechtModule, finrank_spechtModule, ofPartition_shapePartition, hchar,
    YoungDiagram.card_ofPartition μ]
/-- Partition-indexed form: for $\mu \vdash n$ and $t : \mathrm{YoungTableau}(D(\mu))$,
$e_\mu c_t = c_t$ after transporting along `YoungDiagram.card_ofPartition μ`. -/
@[simp]
theorem centralIdempotent_mul_youngSymmetrizerOver (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (μ : n.Partition) (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    centralIdempotent k μ *
        MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
          (YoungTableau.youngSymmetrizerOver k t) =
      MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
        (YoungTableau.youngSymmetrizerOver k t) := by
  rw [← domCongr_centralIdempotent_shapePartition k μ, ← map_mul,
    centralIdempotent_shapePartition_mul_youngSymmetrizerOver]
/-- Partition-indexed orthogonality: for $\mu, \nu \vdash n$ with $\mu \ne \nu$ and
$t : \mathrm{YoungTableau}(D(\nu))$, $e_\mu c_t = 0$. -/
theorem centralIdempotent_mul_youngSymmetrizerOver_of_ne (k : Type*) [Field k] [CharZero k]
    {n : ℕ} {μ ν : n.Partition} (h : μ ≠ ν) (t : YoungTableau (YoungDiagram.ofPartition ν)) :
    centralIdempotent k μ *
        MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition ν)).permCongrHom
          (YoungTableau.youngSymmetrizerOver k t) = 0 := by
  rw [← centralIdempotent_mul_youngSymmetrizerOver k ν t, ← mul_assoc,
    centralIdempotent_mul_of_ne k h, zero_mul]
/-- The principal Specht left ideal $k[S_{|\mu|}] c_t$ generated by `youngSymmetrizerOver k t`. -/
noncomputable def spechtIdealOver (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) : Submodule (MonoidAlgebra k (Equiv.Perm (Fin μ.card)))
      (MonoidAlgebra k (Equiv.Perm (Fin μ.card))) :=
  Submodule.span (MonoidAlgebra k (Equiv.Perm (Fin μ.card))) {YoungTableau.youngSymmetrizerOver k t}
/-- Definitional unfolding of `RepresentationTheory.Symmetric.spechtIdealOver`. -/
theorem spechtIdealOver_def (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) : spechtIdealOver k t = Submodule.span
      (MonoidAlgebra k (Equiv.Perm (Fin μ.card))) {YoungTableau.youngSymmetrizerOver k t} := (rfl)
@[simp]
theorem mem_spechtIdealOver_iff (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) (x : MonoidAlgebra k (Equiv.Perm (Fin μ.card))) :
    x ∈ spechtIdealOver k t ↔ ∃ a : MonoidAlgebra k (Equiv.Perm (Fin μ.card)),
      a * YoungTableau.youngSymmetrizerOver k t = x := by
  simp only [spechtIdealOver_def, Submodule.mem_span_singleton, smul_eq_mul]
@[simp]
theorem spechtIdealOver_le_iff (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) (I : Submodule (MonoidAlgebra k (Equiv.Perm (Fin μ.card)))
      (MonoidAlgebra k (Equiv.Perm (Fin μ.card)))) :
    spechtIdealOver k t ≤ I ↔ YoungTableau.youngSymmetrizerOver k t ∈ I := by
  rw [spechtIdealOver_def, Submodule.span_singleton_le_iff_mem]
/-- The generator `youngSymmetrizerOver k t` belongs to `spechtIdealOver k t`. -/
theorem youngSymmetrizerOver_mem_spechtIdealOver (k : Type*) [Field k] [CharZero k]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    YoungTableau.youngSymmetrizerOver k t ∈ spechtIdealOver k t :=
  Submodule.mem_span_singleton_self _
/-- Over a characteristic-zero field $k$, `youngSymmetrizerOver k t` is nonzero. -/
theorem youngSymmetrizerOver_ne_zero (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) : YoungTableau.youngSymmetrizerOver k t ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x ↦ x.coeff (1 : Equiv.Perm (Fin μ.card))) h
  rw [YoungTableau.youngSymmetrizerOver_coeff, YoungTableau.youngSymmetrizer_coeff_one, map_one,
    MonoidAlgebra.coeff_zero] at h1; exact one_ne_zero h1
/-- `spechtIdealOver k t` is a nonzero left ideal. -/
theorem spechtIdealOver_ne_bot (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) : spechtIdealOver k t ≠ ⊥ := by
  rw [spechtIdealOver_def, ne_eq, Submodule.span_singleton_eq_bot]
  exact youngSymmetrizerOver_ne_zero k t
/-- `spechtIdealOver k t` is an atom of the lattice of left ideals of $k[S_{|\mu|}]$. -/
theorem isAtom_spechtIdealOver (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) : IsAtom (spechtIdealOver k t) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin μ.card)) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  refine ⟨spechtIdealOver_ne_bot k t, fun W hW ↦ ?_⟩; by_contra hWne
  have hex : ∃ w ∈ W, YoungTableau.youngSymmetrizerOver k t * w ≠ 0 := by
    by_contra hall; push Not at hall
    refine hWne (Submodule.eq_bot_of_forall_isNilpotent fun x hx ↦ ⟨2, ?_⟩)
    obtain ⟨a, rfl⟩ := (mem_spechtIdealOver_iff k t x).mp (hW.le hx)
    rw [sq, mul_assoc, hall _ hx, mul_zero]
  obtain ⟨w, hwW, hcw⟩ := hex
  obtain ⟨a, rfl⟩ := (mem_spechtIdealOver_iff k t w).mp (hW.le hwW)
  obtain ⟨κ, hκ⟩ := YoungTableau.exists_eq_smul_youngSymmetrizerOver_mul_mul k t a
  have hcw' : YoungTableau.youngSymmetrizerOver k t * (a * YoungTableau.youngSymmetrizerOver k t) =
      κ • YoungTableau.youngSymmetrizerOver k t := by rw [← mul_assoc, hκ]
  have hκne : κ ≠ 0 := fun h0 ↦ hcw (by rw [hcw', h0, zero_smul])
  have hinv : (algebraMap k (MonoidAlgebra k (Equiv.Perm (Fin μ.card))) κ⁻¹) •
      (κ • YoungTableau.youngSymmetrizerOver k t) ∈ W :=
    W.smul_mem _ (by rw [← hcw', ← smul_eq_mul]; exact W.smul_mem _ hwW)
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, smul_smul, inv_mul_cancel₀ hκne,
    one_smul] at hinv
  exact absurd ((spechtIdealOver_le_iff k t W).mpr hinv) hW.not_ge
/-- `spechtIdealOver k t` is a simple left $k[S_{|\mu|}]$-module. -/
theorem isSimpleModule_spechtIdealOver (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    IsSimpleModule (MonoidAlgebra k (Equiv.Perm (Fin μ.card))) (spechtIdealOver k t) :=
  isSimpleModule_iff_isAtom.mpr (isAtom_spechtIdealOver k t)
/-- Finite-dimensionality of `spechtIdealOver k t` over `k`. -/
noncomputable instance instModuleFiniteSpechtIdealOver (k : Type*) [Field k] [CharZero k]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    Module.Finite k ((spechtIdealOver k t).restrictScalars k) :=
  FiniteDimensional.finiteDimensional_submodule ((spechtIdealOver k t).restrictScalars k)
/-- Dimension of `spechtIdealOver k t` over $k$ equals `standardCount μ`. -/
theorem finrank_spechtIdealOver (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    Module.finrank k ((spechtIdealOver k t).restrictScalars k) = standardCount μ := by
  have hI : ((spechtIdealOver k t).restrictScalars k) =
      (Ideal.span {YoungTableau.youngSymmetrizerOver k t} :
        Ideal (MonoidAlgebra k (Equiv.Perm (Fin μ.card)))).restrictScalars k :=
    Submodule.ext fun x ↦ (mem_spechtIdealOver_iff k t x).trans Ideal.mem_span_singleton'.symm
  rw [hI]; change Module.finrank k (Ideal.span {YoungTableau.youngSymmetrizerOver k t} :
    Ideal (MonoidAlgebra k (Equiv.Perm (Fin μ.card)))) = _
  have hf : (standardCount μ : k) ≠ 0 := Nat.cast_ne_zero.mpr (standardCount_pos μ).ne'
  have hd : (μ.card.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr μ.card.factorial_ne_zero
  have h := Representation.mul_char_ofModule'_span_singleton
    (show YoungTableau.youngSymmetrizerOver k t * YoungTableau.youngSymmetrizerOver k t =
        algebraMap ℚ k ((μ.card.factorial : ℚ) / (standardCount μ : ℚ)) •
          YoungTableau.youngSymmetrizerOver k t by
      rw [YoungTableau.youngSymmetrizerOver_sq, YoungTableau.finrank_spechtIdeal]) 1
  simp only [inv_one, mul_one, inv_mul_cancel, YoungTableau.youngSymmetrizerOver_coeff,
    YoungTableau.youngSymmetrizer_coeff_one, map_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Representation.char_one, map_div₀,
    map_natCast] at h
  apply Nat.cast_injective (R := k); field_simp at h; linear_combination h
/-- Partition-indexed dimension formula for `spechtIdealOver k t`. -/
theorem finrank_spechtIdealOver_ofPartition (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (μ : n.Partition) (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    Module.finrank k ((spechtIdealOver k t).restrictScalars k) =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [finrank_spechtIdealOver, finrank_spechtModule]
end RepresentationTheory.Symmetric

namespace TauCeti.StandardYoungTableau
open RepresentationTheory.Symmetric
/-- Young's lexicographic row-index order on standard Young tableaux. -/
@[expose] def RowIndexLt {μ : YoungDiagram} (t₁ t₂ : StandardYoungTableau μ) : Prop :=
  Pi.Lex (· < ·) (· < ·) (fun i : Fin μ.card ↦ YoungTableau.rowIndex t₁.toTableau i)
    (fun i : Fin μ.card ↦ YoungTableau.rowIndex t₂.toTableau i)
/-- Definitional unfolding of `TauCeti.StandardYoungTableau.RowIndexLt`. -/
theorem rowIndexLt_def {μ : YoungDiagram} (t₁ t₂ : StandardYoungTableau μ) : RowIndexLt t₁ t₂ =
    Pi.Lex (· < ·) (· < ·) (fun i : Fin μ.card ↦ YoungTableau.rowIndex t₁.toTableau i)
      (fun i : Fin μ.card ↦ YoungTableau.rowIndex t₂.toTableau i) := (rfl)
private theorem eq_symm_of_forall_lt_rowIndex_eq {μ : YoungDiagram}
    {t₁ t₂ : StandardYoungTableau μ} (p : Fin μ.card → Prop)
    (hp_down : ∀ {m j : Fin μ.card}, p m → j < m → p j)
    (hrow : ∀ m : Fin μ.card, p m →
      YoungTableau.rowIndex t₁.toTableau m = YoungTableau.rowIndex t₂.toTableau m) :
    ∀ m : Fin μ.card, p m → t₁.toTableau.symm m = t₂.toTableau.symm m := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨m₀, hm₀1, hm₀2⟩ := hnot
  let S := Finset.univ.filter fun m ↦ p m ∧ t₁.toTableau.symm m ≠ t₂.toTableau.symm m
  have hS : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀1, hm₀2⟩⟩
  let k := S.min' hS; obtain ⟨_, hpk, hk_ne⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hk_min : ∀ j < k, t₁.toTableau.symm j = t₂.toTableau.symm j := fun j hj ↦ by_contra
    fun hj_ne ↦ not_le_of_gt hj (Finset.min'_le S j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_down hpk hj, hj_ne⟩))
  set c₁ := t₁.toTableau.symm k; set c₂ := t₂.toTableau.symm k
  have hr : c₁.val.1 = c₂.val.1 := by
    have hk := hrow k hpk; rwa [YoungTableau.rowIndex_def, YoungTableau.rowIndex_def] at hk
  rcases lt_or_gt_of_ne (fun hc : c₁.val.2 = c₂.val.2 ↦ hk_ne (Subtype.ext (Prod.ext hr hc))) with
      hc_lt | hc_gt
  · have hst : t₂ c₁ < k := by
      have h1 := t₂.row_strict hc_lt ((μ.mem_cells c₂.val).mp c₂.property)
      rwa [show (⟨(c₂.val.1, c₁.val.2), _⟩ : ↥μ.cells) = c₁ from Subtype.ext (Prod.ext hr.symm rfl),
        show t₂ c₂ = k from t₂.toTableau.apply_symm_apply k] at h1
    exact hst.ne (t₁.toTableau.symm.injective
      ((hk_min (t₂ c₁) hst).trans (t₂.toTableau.symm_apply_apply c₁)))
  · have hst : t₁ c₂ < k := by
      have h1 := t₁.row_strict hc_gt ((μ.mem_cells c₁.val).mp c₁.property)
      rwa [show (⟨(c₁.val.1, c₂.val.2), _⟩ : ↥μ.cells) = c₂ from Subtype.ext (Prod.ext hr rfl),
        show t₁ c₁ = k from t₁.toTableau.apply_symm_apply k] at h1
    exact hst.ne (t₂.toTableau.symm.injective
      ((hk_min (t₁ c₂) hst).symm.trans (t₁.toTableau.symm_apply_apply c₂)))
/-- Two standard Young tableaux with identical label row-index vectors are equal. -/
theorem eq_of_rowIndex_eq {μ : YoungDiagram} {t₁ t₂ : StandardYoungTableau μ}
    (hrow : ∀ i : Fin μ.card,
      YoungTableau.rowIndex t₁.toTableau i = YoungTableau.rowIndex t₂.toTableau i) :
    t₁ = t₂ := by
  have hsymm := eq_symm_of_forall_lt_rowIndex_eq (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun m _ ↦ hrow m)
  refine ext fun c ↦ ?_; have hc := hsymm (t₂ c) trivial
  change t₁.toTableau.symm (t₂.toTableau c) = t₂.toTableau.symm (t₂.toTableau c) at hc
  rw [t₂.toTableau.symm_apply_apply] at hc; exact t₁.toTableau.eq_symm_apply.mp hc.symm
/-- Strict irreflexivity of `RowIndexLt`. -/
theorem rowIndexLt_irrefl {μ : YoungDiagram} (t : StandardYoungTableau μ) : ¬ RowIndexLt t t :=
  fun ⟨_, _, hlt⟩ ↦ lt_irrefl _ hlt
/-- Strict transitivity of `RowIndexLt`. -/
theorem RowIndexLt.trans {μ : YoungDiagram} {t₁ t₂ t₃ : StandardYoungTableau μ}
    (h₁₂ : RowIndexLt t₁ t₂) (h₂₃ : RowIndexLt t₂ t₃) : RowIndexLt t₁ t₃ :=
  @lt_trans (Lex _) _ (toLex fun i ↦ YoungTableau.rowIndex t₁.toTableau i)
    (toLex fun i ↦ YoungTableau.rowIndex t₂.toTableau i)
    (toLex fun i ↦ YoungTableau.rowIndex t₃.toTableau i) h₁₂ h₂₃
/-- Trichotomy of `RowIndexLt` on `StandardYoungTableau μ`. -/
theorem rowIndexLt_trichotomous {μ : YoungDiagram} (t₁ t₂ : StandardYoungTableau μ) :
    RowIndexLt t₁ t₂ ∨ t₁ = t₂ ∨ RowIndexLt t₂ t₁ := by
  rcases @lt_trichotomy (Lex _) _ (toLex fun i ↦ YoungTableau.rowIndex t₁.toTableau i)
    (toLex fun i ↦ YoungTableau.rowIndex t₂.toTableau i) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (eq_of_rowIndex_eq (congrFun (ofLex_inj.mp h))))
  · exact Or.inr (Or.inr h)
/-- **Young's triangularity**: if $t_1 < t_2$, a row of $t_1$ meets a column of $t_2$ twice. -/
theorem rowMeetsColumnTwice_of_rowIndexLt {μ : YoungDiagram} {t₁ t₂ : StandardYoungTableau μ}
    (hlt : RowIndexLt t₁ t₂) : YoungTableau.RowMeetsColumnTwice t₁.toTableau t₂.toTableau := by
  obtain ⟨k, hprev, hrow_lt⟩ := hlt
  have hprev_cell := eq_symm_of_forall_lt_rowIndex_eq (· < k) (fun hm hj ↦ hj.trans hm) hprev
  set c₁ := t₁.toTableau.symm k; set c₂ := t₂.toTableau.symm k
  have hrow_lt' : c₁.val.1 < c₂.val.1 := by
    change YoungTableau.rowIndex t₁.toTableau k < YoungTableau.rowIndex t₂.toTableau k at hrow_lt
    rwa [YoungTableau.rowIndex_def, YoungTableau.rowIndex_def] at hrow_lt
  have hcol_lt : c₂.val.2 < c₁.val.2 := by
    by_contra hge
    have hmem_mid := μ.up_left_mem hrow_lt'.le le_rfl ((μ.mem_cells c₂.val).mp c₂.property)
    let mid : ↥μ.cells := ⟨(c₁.val.1, c₂.val.2), (μ.mem_cells _).mpr hmem_mid⟩
    have hmid_lt : t₂ mid < k := by
      have h1 := t₂.col_strict hrow_lt' ((μ.mem_cells c₂.val).mp c₂.property)
      rwa [show t₂ c₂ = k from t₂.toTableau.apply_symm_apply k] at h1
    have hc₁_le_mid : t₂ c₁ ≤ t₂ mid := by
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt_col
      · rw [show c₁ = mid from Subtype.ext (Prod.ext rfl heq)]
      · have h1 := t₂.row_strict hlt_col hmem_mid
        rw [show (⟨(c₁.val.1, c₁.val.2), _⟩ : ↥μ.cells) = c₁ from Subtype.ext rfl,
          show (⟨(c₁.val.1, c₂.val.2), hmem_mid⟩ : ↥μ.cells) = mid from Subtype.ext rfl] at h1
        exact h1.le
    have hc₁_lt : t₂ c₁ < k := lt_of_le_of_lt hc₁_le_mid hmid_lt
    exact hc₁_lt.ne (t₁.toTableau.symm.injective
      ((hprev_cell (t₂ c₁) hc₁_lt).trans (t₂.toTableau.symm_apply_apply c₁)))
  have hd_mem := μ.up_left_mem le_rfl hcol_lt.le ((μ.mem_cells c₁.val).mp c₁.property)
  let d : ↥μ.cells := ⟨(c₁.val.1, c₂.val.2), (μ.mem_cells _).mpr hd_mem⟩
  have hd_lt : t₁ d < k := by
    have h1 := t₁.row_strict hcol_lt ((μ.mem_cells c₁.val).mp c₁.property)
    rwa [show t₁ c₁ = k from t₁.toTableau.apply_symm_apply k] at h1
  refine (YoungTableau.rowMeetsColumnTwice_def _ _).mpr ⟨t₁ d, k, hd_lt.ne, ?_, ?_⟩
  · change YoungTableau.rowIndex t₁.toTableau (t₁.toTableau d) =
      YoungTableau.rowIndex t₁.toTableau k
    rw [YoungTableau.rowIndex_apply, YoungTableau.rowIndex_def]
  · rw [YoungTableau.colIndex_def, ← hprev_cell (t₁ d) hd_lt]
    change (t₁.toTableau.symm (t₁.toTableau d)).val.2 = _
    rw [t₁.toTableau.symm_apply_apply, YoungTableau.colIndex_def]
/-- When $t_1 < t_2$ in `RowIndexLt`, $c_{t_2} c_{t_1} = 0$ in $k[S_{|\mu|}]$. -/
theorem youngSymmetrizerOver_mul_eq_zero_of_rowIndexLt (k : Type*) [Semiring k] [Algebra ℚ k]
    {μ : YoungDiagram} {t₁ t₂ : StandardYoungTableau μ} (hlt : RowIndexLt t₁ t₂) :
    YoungTableau.youngSymmetrizerOver k t₂.toTableau *
      YoungTableau.youngSymmetrizerOver k t₁.toTableau = 0 :=
  YoungTableau.youngSymmetrizerOver_mul_eq_zero_of_rowMeetsColumnTwice k
    (rowMeetsColumnTwice_of_rowIndexLt hlt)
end TauCeti.StandardYoungTableau

namespace RepresentationTheory.Symmetric
open TauCeti
/-- **Complete-lattice independence of the standard Specht left ideals** (diagram-indexed). -/
theorem iSupIndep_spechtIdealOver_shape (k : Type*) [Field k] [CharZero k] (D : YoungDiagram) :
    iSupIndep (fun t : StandardYoungTableau D ↦ spechtIdealOver k t.toTableau) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s f hmem hsum t ht; by_contra hft
  let g : StandardYoungTableau D → Lex (Fin D.card → ℕ) :=
    fun u ↦ toLex fun i ↦ YoungTableau.rowIndex u.toTableau i
  obtain ⟨t₀, ht₀S, hmin⟩ := (s.filter fun u ↦ f u ≠ 0).exists_minimalFor g
    ⟨t, Finset.mem_filter.mpr ⟨ht, hft⟩⟩
  obtain ⟨ht₀_s, hft₀⟩ := Finset.mem_filter.mp ht₀S
  have hmul0 : (∑ u ∈ s, f u) * YoungTableau.youngSymmetrizerOver k t₀.toTableau = 0 := by
    rw [hsum, zero_mul]
  rw [Finset.sum_mul, Finset.sum_eq_single t₀] at hmul0
  · obtain ⟨a₀, ha₀⟩ := (mem_spechtIdealOver_iff k t₀.toTableau (f t₀)).mp (hmem t₀ ht₀_s)
    rw [← ha₀, mul_assoc, YoungTableau.youngSymmetrizerOver_sq_eq_prod_hookLength,
      mul_smul_comm, ha₀] at hmul0
    exact hft₀ ((smul_eq_zero.mp hmul0).resolve_left (Finset.prod_ne_zero_iff.mpr fun c _ ↦
      Nat.cast_ne_zero.mpr (D.hookLength_pos c).ne'))
  · intro u hus hu_ne; by_cases hfu : f u = 0
    · rw [hfu, zero_mul]
    · have hgt : StandardYoungTableau.RowIndexLt t₀ u := by
        rcases StandardYoungTableau.rowIndexLt_trichotomous t₀ u with h1 | h2 | h3
        · exact h1
        · exact absurd h2.symm hu_ne
        · exact absurd (h3 : g u < g t₀)
            (not_lt_of_ge (hmin (Finset.mem_filter.mpr ⟨hus, hfu⟩) (show g u < g t₀ from h3).le))
      obtain ⟨a, ha⟩ := (mem_spechtIdealOver_iff k u.toTableau (f u)).mp (hmem u hus)
      rw [← ha, mul_assoc,
        StandardYoungTableau.youngSymmetrizerOver_mul_eq_zero_of_rowIndexLt k hgt, mul_zero]
  · exact fun habs ↦ absurd ht₀_s habs
/-- **Complete-lattice independence of the standard Specht left ideals** (partition-indexed). -/
theorem iSupIndep_spechtIdealOver (k : Type*) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition) :
    iSupIndep (fun t : StandardYoungTableau (YoungDiagram.ofPartition μ) ↦
      spechtIdealOver k t.toTableau) := iSupIndep_spechtIdealOver_shape k _
private theorem iSupIndep_restrictScalars (R : Type*) {ι A M : Type*} [Ring R] [Ring A]
    [AddCommGroup M] [Module R M] [Module A M] [SMul R A] [IsScalarTower R A M]
    {I : ι → Submodule A M} (hI : iSupIndep I) : iSupIndep (fun i ↦ (I i).restrictScalars R) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero I).mp hI

/-- The two-sided isotypic ideal $I_\mu = k[S_n] e_\mu$ generated by `centralIdempotent k μ`. -/
noncomputable def isotypicIdeal (k : Type*) [Field k] {n : ℕ} (μ : n.Partition) :
    Submodule (MonoidAlgebra k (Equiv.Perm (Fin n))) (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span (MonoidAlgebra k (Equiv.Perm (Fin n))) {centralIdempotent k μ}

/-- Definitional unfolding of `RepresentationTheory.Symmetric.isotypicIdeal`. -/
theorem isotypicIdeal_def (k : Type*) [Field k] {n : ℕ} (μ : n.Partition) :
    isotypicIdeal k μ =
      Submodule.span (MonoidAlgebra k (Equiv.Perm (Fin n))) {centralIdempotent k μ} := (rfl)

/-- Membership in `isotypicIdeal k μ` is equivalent to `x * centralIdempotent k μ = x`. -/
theorem mem_isotypicIdeal_iff (k : Type*) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition)
    (x : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    x ∈ isotypicIdeal k μ ↔ x * centralIdempotent k μ = x := by
  rw [isotypicIdeal_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha, smul_eq_mul, mul_assoc, centralIdempotent_mul_self],
    fun hx ↦ ⟨x, hx⟩⟩

/-- `isotypicIdeal k μ` equals the principal left ideal generated by `centralCharElement k μ`. -/
theorem isotypicIdeal_eq_span_centralCharElement (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (μ : n.Partition) : isotypicIdeal k μ =
      Submodule.span (MonoidAlgebra k (Equiv.Perm (Fin n))) {centralCharElement k μ} := by
  refine le_antisymm ?_ ?_ <;> rw [isotypicIdeal_def, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton]
  · exact ⟨algebraMap k _ ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : k) / (n.factorial : k)),
      by rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, ← centralIdempotent_def]⟩
  · exact ⟨algebraMap k _ ((n.factorial : k) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : k)),
      by rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
        ← centralCharElement_eq_smul_centralIdempotent]⟩

/-- **Independence of the isotypic ideals**: `isotypicIdeal k` is `iSupIndep`. -/
theorem iSupIndep_isotypicIdeal (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    iSupIndep (fun μ : n.Partition ↦ isotypicIdeal k μ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s f hmem hsum μ hμ
  have hmul : (∑ ν ∈ s, f ν) * centralIdempotent k μ = 0 := by rw [hsum, zero_mul]
  rw [Finset.sum_mul, Finset.sum_eq_single μ] at hmul
  · rwa [(mem_isotypicIdeal_iff k μ (f μ)).mp (hmem μ hμ)] at hmul
  · intro ν hνs hne; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hmem ν hνs)
    rw [← ha, smul_eq_mul, mul_assoc, centralIdempotent_mul_of_ne k hne, mul_zero]
  · exact fun habs ↦ absurd hμ habs

/-- **Exhaustion of the group algebra**: $\bigsqcup_{\mu \vdash n} I_\mu = \top$ in $k[S_n]$. -/
theorem iSup_isotypicIdeal_eq_top (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    (⨆ μ : n.Partition, isotypicIdeal k μ) = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [show x = ∑ μ : n.Partition, x * centralIdempotent k μ by
    rw [← Finset.mul_sum, sum_centralIdempotent_eq_one, mul_one]]
  refine Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem μ ?_
  rw [mem_isotypicIdeal_iff, mul_assoc, centralIdempotent_mul_self]

/-- Finite-dimensionality of `isotypicIdeal k μ` over `k`. -/
noncomputable instance instModuleFiniteIsotypicIdeal (k : Type*) [Field k]
    {n : ℕ} (μ : n.Partition) : Module.Finite k ((isotypicIdeal k μ).restrictScalars k) :=
  FiniteDimensional.finiteDimensional_submodule ((isotypicIdeal k μ).restrictScalars k)

/-- Dimension of each isotypic ideal $I_\mu = k[S_n] e_\mu$ over $k$ is $(f^\mu)^2$. -/
theorem finrank_isotypicIdeal (k : Type*) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition) :
    Module.finrank k ((isotypicIdeal k μ).restrictScalars k) =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
  have hle : ∀ ν : n.Partition, Module.finrank ℚ (spechtModule (R := ℚ) ν) ^ 2 ≤
      Module.finrank k ((isotypicIdeal k ν).restrictScalars k) := fun ν ↦ by
    set D := YoungDiagram.ofPartition ν
    let φ := MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition ν)).permCongrHom
    let J : StandardYoungTableau D → Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
      fun t ↦ ((spechtIdealOver k t.toTableau).restrictScalars k).map φ.toLinearEquiv.toLinearMap
    have hJ_ind : iSupIndep J := by
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s f hmem hsum t ht; classical
      have hpre : ∀ u ∈ s, ∃ g ∈ spechtIdealOver k u.toTableau, φ g = f u := fun u hu ↦
        let ⟨g, hg1, hg2⟩ := Submodule.mem_map.mp (hmem u hu); ⟨g, hg1, hg2⟩
      let g := fun u ↦ if hu : u ∈ s then (hpre u hu).choose else 0
      have hg_sum : ∑ u ∈ s, g u = 0 := φ.injective <| by
        rw [map_sum, map_zero, Finset.sum_congr rfl fun u hu ↦
          by simp only [g, hu, ↓reduceDIte]; exact (hpre u hu).choose_spec.2, hsum]
      have hg_t := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (iSupIndep_spechtIdealOver k ν) s g
        (fun u hu ↦ by simp only [g, hu, ↓reduceDIte]; exact (hpre u hu).choose_spec.1) hg_sum t ht
      rw [← (by simp only [g, ht, ↓reduceDIte]; exact (hpre t ht).choose_spec.2 : φ (g t) = f t),
        hg_t, map_zero]
    have hJ_le : (⨆ t : StandardYoungTableau D, J t) ≤ (isotypicIdeal k ν).restrictScalars k := by
      refine iSup_le fun t _ ⟨x, hx, hxt⟩ ↦ ?_; subst hxt
      obtain ⟨a, rfl⟩ := (mem_spechtIdealOver_iff k t.toTableau x).mp hx
      change φ (a * YoungTableau.youngSymmetrizerOver k t.toTableau) ∈ isotypicIdeal k ν
      rw [mem_isotypicIdeal_iff, map_mul, mul_assoc, centralIdempotent_comm,
        centralIdempotent_mul_youngSymmetrizerOver k ν t.toTableau]
    have hfin_sup : Module.finrank k ↥(⨆ t : StandardYoungTableau D, J t) =
        Module.finrank ℚ (spechtModule (R := ℚ) ν) ^ 2 := by
      rw [finrank_iSup_eq_sum_finrank_of_iSupIndep hJ_ind, Finset.sum_congr rfl fun t _ ↦
        (LinearEquiv.finrank_map_eq φ.toLinearEquiv _).trans
          (finrank_spechtIdealOver_ofPartition k ν t.toTableau), Finset.sum_const, Finset.card_univ,
        ← standardCount_def, ← finrank_spechtModule, smul_eq_mul, sq]
    rw [← hfin_sup]; exact Submodule.finrank_mono hJ_le
  have htop_k : (⨆ ν : n.Partition, (isotypicIdeal k ν).restrictScalars k) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Submodule.iSup_induction (p := fun ν : n.Partition ↦
        isotypicIdeal k ν) (x := x) ((iSup_isotypicIdeal_eq_top k n).symm ▸ Submodule.mem_top)
      (fun ν _ h ↦ Submodule.mem_iSup_of_mem ν h) (Submodule.zero_mem _)
      (fun _ _ ↦ Submodule.add_mem _)
  have h1 := finrank_iSup_eq_sum_finrank_of_iSupIndep
    (iSupIndep_restrictScalars k (iSupIndep_isotypicIdeal k n))
  rw [htop_k, finrank_top,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin n)) k),
    Fintype.card_perm, Fintype.card_fin] at h1
  by_contra hne; exact (Finset.sum_lt_sum (fun ν _ ↦ hle ν)
    ⟨μ, Finset.mem_univ μ, lt_of_le_of_ne (hle μ) (Ne.symm hne)⟩).ne
    (by rw [sum_finrank_spechtModule_sq, h1.symm])

/-- **Wedderburn decomposition of each isotypic block** (diagram-indexed). -/
theorem iSup_spechtIdealOver_shape_eq_span_centralIdempotent (k : Type*) [Field k] [CharZero k]
    (D : YoungDiagram) : (⨆ t : StandardYoungTableau D, spechtIdealOver k t.toTableau) =
      Submodule.span (MonoidAlgebra k (Equiv.Perm (Fin D.card)))
        {centralIdempotent k (shapePartition D)} := by
  rw [← isotypicIdeal_def]
  have hle : (⨆ t : StandardYoungTableau D, spechtIdealOver k t.toTableau) ≤
      isotypicIdeal k (shapePartition D) := iSup_le fun t ↦ (spechtIdealOver_le_iff k _ _).mpr <| by
    rw [mem_isotypicIdeal_iff, centralIdempotent_comm,
      centralIdempotent_shapePartition_mul_youngSymmetrizerOver]
  have hfin_lhs : Module.finrank k
      ↥(⨆ t : StandardYoungTableau D, (spechtIdealOver k t.toTableau).restrictScalars k) =
      Module.finrank ℚ (spechtModule (R := ℚ) (shapePartition D)) ^ 2 := by
    rw [finrank_iSup_eq_sum_finrank_of_iSupIndep
      (iSupIndep_restrictScalars k (iSupIndep_spechtIdealOver_shape k D)), Finset.sum_congr rfl
      fun t _ ↦ finrank_spechtIdealOver k t.toTableau, Finset.sum_const, Finset.card_univ,
      ← standardCount_def, smul_eq_mul, ← sq, finrank_spechtModule, ofPartition_shapePartition]
  have hfin_eq : Module.finrank k
      ((⨆ t : StandardYoungTableau D, spechtIdealOver k t.toTableau).restrictScalars k) =
      Module.finrank k ((isotypicIdeal k (shapePartition D)).restrictScalars k) :=
    le_antisymm (Submodule.finrank_mono (Submodule.restrictScalars_mono k hle)) <| by
      rw [finrank_isotypicIdeal k (shapePartition D), ← hfin_lhs]
      exact Submodule.finrank_mono (iSup_le fun t ↦ Submodule.restrictScalars_mono k
        (le_iSup (fun u : StandardYoungTableau D ↦ spechtIdealOver k u.toTableau) t))
  ext x; exact SetLike.ext_iff.mp
    (Submodule.eq_of_le_of_finrank_eq (Submodule.restrictScalars_mono k hle) hfin_eq) x

/-- Transport of a `MonoidAlgebra` left ideal along a group isomorphism `G₁ ≃* G₂`. -/
noncomputable def domCongrIdeal (k : Type*) [CommSemiring k] {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (I : Submodule (MonoidAlgebra k G₁) (MonoidAlgebra k G₁)) :
    Submodule (MonoidAlgebra k G₂) (MonoidAlgebra k G₂) where
  carrier := MonoidAlgebra.domCongr k k e '' (I : Set (MonoidAlgebra k G₁))
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, map_add _ a b⟩
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩; refine ⟨(MonoidAlgebra.domCongr k k e).symm c * a, I.smul_mem _ ha, ?_⟩
    rw [smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]

@[simp]
theorem mem_domCongrIdeal_iff (k : Type*) [CommSemiring k] {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (I : Submodule (MonoidAlgebra k G₁) (MonoidAlgebra k G₁))
    (y : MonoidAlgebra k G₂) :
    y ∈ domCongrIdeal k e I ↔ (MonoidAlgebra.domCongr k k e).symm y ∈ I := by
  change y ∈ MonoidAlgebra.domCongr k k e '' (I : Set (MonoidAlgebra k G₁)) ↔ _
  exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [AlgEquiv.symm_apply_apply],
    fun hy ↦ ⟨_, hy, AlgEquiv.apply_symm_apply _ y⟩⟩

/-- **Wedderburn decomposition of each isotypic block** (partition-indexed in $k[S_n]$). -/
theorem iSup_spechtIdealOver_eq_span_centralIdempotent (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (μ : n.Partition) :
    (⨆ t : StandardYoungTableau (YoungDiagram.ofPartition μ),
        domCongrIdeal k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
          (spechtIdealOver k t.toTableau)) =
      Submodule.span (MonoidAlgebra k (Equiv.Perm (Fin n))) {centralIdempotent k μ} := by
  let e := (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
  let φ := MonoidAlgebra.domCongr k k e; refine le_antisymm ?_ ?_
  · refine iSup_le fun t y hy ↦ ?_
    obtain ⟨a, ha⟩ := (mem_spechtIdealOver_iff k t.toTableau _).mp
      ((mem_domCongrIdeal_iff k e _ y).mp hy)
    have hy' : y = φ a * φ (YoungTableau.youngSymmetrizerOver k t.toTableau) := by
      rw [← map_mul, ha]; exact (AlgEquiv.apply_symm_apply φ y).symm
    rw [← isotypicIdeal_def, mem_isotypicIdeal_iff, hy', mul_assoc, centralIdempotent_comm,
      centralIdempotent_mul_youngSymmetrizerOver]
  · rw [Submodule.span_singleton_le_iff_mem]
    have hM : (⨆ t : StandardYoungTableau (YoungDiagram.ofPartition μ),
        spechtIdealOver k t.toTableau) ≤ domCongrIdeal k e.symm
          (⨆ t : StandardYoungTableau (YoungDiagram.ofPartition μ),
            domCongrIdeal k e (spechtIdealOver k t.toTableau)) :=
      iSup_le fun t x hx ↦ (mem_domCongrIdeal_iff k e.symm _ x).mpr <|
        Submodule.mem_iSup_of_mem t <| (mem_domCongrIdeal_iff k e _ _).mpr <| by
          rwa [show φ.symm ((MonoidAlgebra.domCongr k k e.symm).symm x) = x from by
            ext σ; simp [φ, MonoidAlgebra.coeff_domCongr]]
    have hc_symm := (mem_domCongrIdeal_iff k e.symm _ _).mp <| hM <| by
      rw [iSup_spechtIdealOver_shape_eq_span_centralIdempotent]
      exact Submodule.mem_span_singleton_self _
    rwa [show (MonoidAlgebra.domCongr k k e.symm).symm
        (centralIdempotent k (shapePartition (YoungDiagram.ofPartition μ))) = centralIdempotent k μ
      from by rw [MonoidAlgebra.domCongr_symm, MulEquiv.symm_symm]; exact
        domCongr_centralIdempotent_shapePartition k μ] at hc_symm

/-- Companion Wedderburn block identity with `centralCharElement k μ`. -/
theorem iSup_spechtIdealOver_eq_span_centralCharElement (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (μ : n.Partition) :
    (⨆ t : StandardYoungTableau (YoungDiagram.ofPartition μ),
        domCongrIdeal k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
          (spechtIdealOver k t.toTableau)) =
      Submodule.span (MonoidAlgebra k (Equiv.Perm (Fin n))) {centralCharElement k μ} := by
  rw [iSup_spechtIdealOver_eq_span_centralIdempotent, ← isotypicIdeal_def,
    isotypicIdeal_eq_span_centralCharElement]
end RepresentationTheory.Symmetric

/-! ### Permutation Embeddings, Subtableau Factorization, and Iterated Branching Orthogonality -/

namespace Equiv.Perm
/-- Group homomorphism $\mathrm{Perm}(\mathrm{Fin}\,n) \to^* \mathrm{Perm}(\mathrm{Fin}\,m)$
extending permutations along $e : \mathrm{Fin}\,n \hookrightarrow \mathrm{Fin}\,m$ by the identity
outside $\mathrm{range}(e)$. -/
def embedOfEmbedding {n m : ℕ} (e : Fin n ↪ Fin m) : Perm (Fin n) →* Perm (Fin m) where
  toFun σ := σ.viaFintypeEmbedding e
  map_one' := by rw [viaFintypeEmbedding, extendDomain_one]
  map_mul' _ _ := by
    rw [viaFintypeEmbedding, viaFintypeEmbedding, viaFintypeEmbedding, extendDomain_mul]

/-- Definitional unfolding of `Equiv.Perm.embedOfEmbedding`. -/
theorem embedOfEmbedding_def {n m : ℕ} (e : Fin n ↪ Fin m) (σ : Perm (Fin n)) :
    embedOfEmbedding e σ = σ.viaFintypeEmbedding e := (rfl)

@[simp, grind =]
theorem embedOfEmbedding_apply_image {n m : ℕ} (e : Fin n ↪ Fin m) (σ : Perm (Fin n)) (i : Fin n) :
    embedOfEmbedding e σ (e i) = e (σ i) := σ.viaFintypeEmbedding_apply_image e i

@[simp, grind =]
theorem embedOfEmbedding_apply_of_notMem {n m : ℕ} (e : Fin n ↪ Fin m) (σ : Perm (Fin n))
    {x : Fin m} (hx : x ∉ Set.range e) :
    embedOfEmbedding e σ x = x := σ.viaFintypeEmbedding_apply_notMem_range e hx

@[simp, grind =]
theorem sign_embedOfEmbedding {n m : ℕ} (e : Fin n ↪ Fin m) (σ : Perm (Fin n)) :
    Perm.sign (embedOfEmbedding e σ) = Perm.sign σ := by
  rw [embedOfEmbedding_def, viaFintypeEmbedding, sign_extendDomain]

/-- Extending permutations along `e : Fin n ↪ Fin m` is injective. -/
theorem embedOfEmbedding_injective {n m : ℕ} (e : Fin n ↪ Fin m) :
    Function.Injective (embedOfEmbedding e) := fun _ _ h ↦ by
  ext i; exact congrArg Fin.val (e.injective <| by
    simpa only [embedOfEmbedding_apply_image] using Perm.congr_fun h (e i))

@[simp]
theorem embedOfEmbedding_castSuccEmb (n : ℕ) :
    embedOfEmbedding (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) = finCastSuccHom n := by
  ext σ x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · rw [embedOfEmbedding_apply_of_notMem _ _ (fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i hi),
      finCastSuccHom_apply_last]
  · change Fin.val (embedOfEmbedding Fin.castSuccEmb σ (Fin.castSuccEmb i)) = _
    rw [embedOfEmbedding_apply_image, finCastSuccHom_apply_castSucc]; rfl

@[simp]
theorem embedOfEmbedding_trans {n k m : ℕ} (e₁ : Fin n ↪ Fin k) (e₂ : Fin k ↪ Fin m) :
    (embedOfEmbedding e₂).comp (embedOfEmbedding e₁) = embedOfEmbedding (e₁.trans e₂) := by
  ext σ x; by_cases hx : x ∈ Set.range (e₁.trans e₂)
  · obtain ⟨i, rfl⟩ := hx
    change Fin.val (embedOfEmbedding e₂ (embedOfEmbedding e₁ σ) (e₂ (e₁ i))) =
      Fin.val (embedOfEmbedding (e₁.trans e₂) σ ((e₁.trans e₂) i))
    simp only [embedOfEmbedding_apply_image]; rfl
  · rw [embedOfEmbedding_apply_of_notMem _ _ hx, MonoidHom.comp_apply]
    by_cases hx₂ : x ∈ Set.range e₂
    · obtain ⟨j, rfl⟩ := hx₂; rw [embedOfEmbedding_apply_image,
        embedOfEmbedding_apply_of_notMem _ _ (fun ⟨i, hi⟩ ↦ hx ⟨i, by simp [hi]⟩)]
    · rw [embedOfEmbedding_apply_of_notMem _ _ hx₂]

/-- **Conjugacy of permutation embeddings**: any two embeddings $e_1, e_2 : \mathrm{Fin}\,n
\hookrightarrow \mathrm{Fin}\,m$ are intertwined by conjugation by some $\tau \in S_m$. -/
theorem exists_conj_embedOfEmbedding {n m : ℕ} (e₁ e₂ : Fin n ↪ Fin m) :
    ∃ τ : Perm (Fin m), ∀ σ : Perm (Fin n),
      embedOfEmbedding e₂ σ = τ * embedOfEmbedding e₁ σ * τ⁻¹ := by
  obtain ⟨τ, hτ⟩ := Perm.exists_extending_pair e₁ e₂ e₁.injective e₂.injective
  have hinv : ∀ a : Fin m, τ⁻¹ (τ a) = a := τ.symm_apply_apply
  have happ : ∀ a : Fin m, τ (τ⁻¹ a) = a := τ.apply_symm_apply
  refine ⟨τ, fun σ ↦ Perm.ext fun x ↦ ?_⟩; by_cases hx : x ∈ Set.range e₂
  · obtain ⟨i, rfl⟩ := hx
    rw [embedOfEmbedding_apply_image, ← hτ (σ i), ← hτ i, Perm.mul_apply, Perm.mul_apply,
      hinv, embedOfEmbedding_apply_image]
  · have hx₁ : τ⁻¹ x ∉ Set.range e₁ := fun ⟨i, hi⟩ ↦ hx ⟨i, by rw [← hτ i, hi, happ]⟩
    rw [embedOfEmbedding_apply_of_notMem _ _ hx, Perm.mul_apply, Perm.mul_apply,
      embedOfEmbedding_apply_of_notMem _ _ hx₁, happ]
end Equiv.Perm

namespace RepresentationTheory.Symmetric
open TauCeti
private theorem mapAlgHom_mapDomain {R S M₁ M₂ : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [Monoid M₁] [Monoid M₂] (f : M₁ → M₂) (x : MonoidAlgebra R M₁) :
    MonoidAlgebra.mapAlgHom M₂ (Algebra.ofId R S) (MonoidAlgebra.mapDomain f x) =
      MonoidAlgebra.mapDomain f (MonoidAlgebra.mapAlgHom M₁ (Algebra.ofId R S) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, MonoidAlgebra.mapDomain_add, hu, hv]
  | single _ _ => simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapAlgHom_single]
end RepresentationTheory.Symmetric

namespace TauCeti.YoungTableau
open RepresentationTheory.Symmetric
private theorem exists_subgroupCharSum_eq_mul_of_le {R G : Type*} [CommRing R] [Group G]
    (χ : G →* R) {H K : Subgroup G} [Fintype H] [Fintype K] (hHK : H ≤ K) :
    ∃ a b : MonoidAlgebra R G, subgroupCharSum χ K = a * subgroupCharSum χ H ∧
      subgroupCharSum χ K = subgroupCharSum χ H * b := by
  classical
  let H_K : Subgroup K := H.subgroupOf K
  let _ : Fintype H_K := Fintype.ofFinite H_K; let _ : Fintype (K ⧸ H_K) := Fintype.ofFinite _
  let eqv : H_K ≃ H :=
      ⟨fun hk ↦ ⟨(hk.val : G), hk.property⟩, fun h ↦ ⟨⟨h.val, hHK h.property⟩, h.property⟩,
    fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  refine ⟨∑ q : K ⧸ H_K, χ (q.out : K) • MonoidAlgebra.of R G (q.out : K),
    ∑ q : K ⧸ H_K, χ ((q.out : K) : G)⁻¹ • MonoidAlgebra.of R G ((q.out : K) : G)⁻¹, ?_, ?_⟩
  · rw [subgroupCharSum_def, subgroupCharSum_def, H_K.sum_eq_sum_leftCosets
        (fun k : K ↦ χ (k : G) • MonoidAlgebra.of R G (k : G)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.mul_sum]
    exact Fintype.sum_equiv eqv _ _ fun hk ↦ by
      simp only [eqv, Equiv.coe_fn_mk, Subgroup.coe_mul, map_mul, MonoidAlgebra.of_apply,
        smul_mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
  · rw [subgroupCharSum_def, subgroupCharSum_def, H_K.sum_eq_sum_rightCosets
        (fun k : K ↦ χ (k : G) • MonoidAlgebra.of R G (k : G)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_mul]
    exact Fintype.sum_equiv eqv _ _ fun hk ↦ by
      simp only [eqv, Equiv.coe_fn_mk, Subgroup.coe_mul, Subgroup.coe_inv, map_mul,
        MonoidAlgebra.of_apply, smul_mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]

/-- **Subtableau factorization of Young symmetrizers** (diagram-indexed, over a ring $R$):
if $D_1 \le D_2$ and $t_2$ extends $t_1$ along $e : \mathrm{Fin}\,|D_1| \hookrightarrow
\mathrm{Fin}\,|D_2|$, then $c_{t_2} = a \cdot e_*(c_{t_1}) \cdot b$. -/
theorem exists_youngSymmetrizer_eq_mul_mapDomain_mul {R : Type*} [CommRing R]
    {D₁ D₂ : YoungDiagram} (hD : D₁ ≤ D₂) (e : Fin D₁.card ↪ Fin D₂.card)
    (t₁ : YoungTableau D₁) (t₂ : YoungTableau D₂)
    (ht : ∀ c (hc : c ∈ D₁),
      t₂ ⟨c, (D₂.mem_cells c).mpr (hD hc)⟩ = e (t₁ ⟨c, (D₁.mem_cells c).mpr hc⟩)) :
    ∃ a b : MonoidAlgebra R (Equiv.Perm (Fin D₂.card)), youngSymmetrizer (R := R) t₂ =
      a * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e)
        (youngSymmetrizer (R := R) t₁) * b := by
  classical
  let ι := Equiv.Perm.embedOfEmbedding e
  have hcell : ∀ i : Fin D₁.card, (t₂.symm (e i) : ℕ × ℕ) = (t₁.symm i : ℕ × ℕ) := fun i ↦ by
    let c := t₁.symm i; have h1 := ht c.val ((D₁.mem_cells c.val).mp c.property)
    rw [show (⟨c.val, _⟩ : ↥D₁.cells) = c from Subtype.ext rfl, t₁.apply_symm_apply] at h1
    rw [← h1, t₂.symm_apply_apply]
  have hrow_map : (rowSubgroup t₁).map ι ≤ rowSubgroup t₂ := by
    rintro _ ⟨σ, hσ, rfl⟩; change σ ∈ rowSubgroup t₁ at hσ; rw [mem_rowSubgroup] at hσ ⊢; intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx; rw [Equiv.Perm.embedOfEmbedding_apply_image, rowIndex_def,
        rowIndex_def, hcell (σ i), hcell i, ← rowIndex_def, ← rowIndex_def]; exact hσ i
    · rw [Equiv.Perm.embedOfEmbedding_apply_of_notMem e σ hx]
  have hcol_map : (colSubgroup t₁).map ι ≤ colSubgroup t₂ := by
    rintro _ ⟨σ, hσ, rfl⟩; change σ ∈ colSubgroup t₁ at hσ; rw [mem_colSubgroup] at hσ ⊢; intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx; rw [Equiv.Perm.embedOfEmbedding_apply_image, colIndex_def,
        colIndex_def, hcell (σ i), hcell i, ← colIndex_def, ← colIndex_def]; exact hσ i
    · rw [Equiv.Perm.embedOfEmbedding_apply_of_notMem e σ hx]
  have hmap_char : ∀ (χ₂ : Equiv.Perm (Fin D₂.card) →* R) (H₁ : Subgroup (Equiv.Perm (Fin D₁.card)))
      [Fintype H₁] [Fintype (H₁.map ι)], MonoidAlgebra.mapDomain ι
        (subgroupCharSum (χ₂.comp ι) H₁) = subgroupCharSum χ₂ (H₁.map ι) := fun χ₂ H₁ _ _ ↦ by
    change MonoidAlgebra.mapDomainRingHom R ι (subgroupCharSum (χ₂.comp ι) H₁) = _
    rw [subgroupCharSum_def, subgroupCharSum_def, map_sum]
    exact Fintype.sum_bijective (fun h : H₁ ↦
        (⟨ι h.val, Subgroup.mem_map_of_mem ι h.property⟩ : H₁.map ι))
      ⟨fun _ _ h ↦ Subtype.ext (Equiv.Perm.embedOfEmbedding_injective e (congrArg Subtype.val h)),
       fun k ↦ let ⟨g, hg, hgi⟩ := Subgroup.mem_map.mp k.property; ⟨⟨g, hg⟩, Subtype.ext hgi⟩⟩ _ _
      fun _ ↦ by simp [MonoidAlgebra.of_apply]
  let χ_sgn := (Units.coeHom R).comp (signLinearCharacter R (Fin D₂.card))
  obtain ⟨a, _, ha, _⟩ := exists_subgroupCharSum_eq_mul_of_le (1 : _ →* R) hrow_map
  obtain ⟨_, b, _, hb⟩ := exists_subgroupCharSum_eq_mul_of_le χ_sgn hcol_map
  refine ⟨a, b, ?_⟩
  rw [youngSymmetrizer_def, youngSymmetrizer_def, MonoidAlgebra.mapDomain_mul,
    rowSymmetrizer_eq_subgroupCharSum, rowSymmetrizer_eq_subgroupCharSum,
    columnAntisymmetrizer_eq_subgroupCharSum, columnAntisymmetrizer_eq_subgroupCharSum,
    ← show (1 : Equiv.Perm (Fin D₂.card) →* R).comp ι = 1 by ext; rfl,
    ← show χ_sgn.comp ι = (Units.coeHom R).comp (signLinearCharacter R (Fin D₁.card)) by
      ext; simp [χ_sgn, ι], hmap_char, hmap_char, ha, hb]; simp only [mul_assoc]

/-- Scalar-extended diagram-indexed subtableau factorization over any commutative
$\mathbb{Q}$-algebra $k$. -/
theorem exists_youngSymmetrizerOver_eq_mul_mapDomain_mul (k : Type*) [CommSemiring k] [Algebra ℚ k]
    {D₁ D₂ : YoungDiagram} (hD : D₁ ≤ D₂) (e : Fin D₁.card ↪ Fin D₂.card)
    (t₁ : YoungTableau D₁) (t₂ : YoungTableau D₂)
    (ht : ∀ c (hc : c ∈ D₁),
      t₂ ⟨c, (D₂.mem_cells c).mpr (hD hc)⟩ = e (t₁ ⟨c, (D₁.mem_cells c).mpr hc⟩)) :
    ∃ a b : MonoidAlgebra k (Equiv.Perm (Fin D₂.card)), youngSymmetrizerOver k t₂ =
      a * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e)
        (youngSymmetrizerOver k t₁) * b := by
  obtain ⟨a₀, b₀, h₀⟩ := exists_youngSymmetrizer_eq_mul_mapDomain_mul (R := ℚ) hD e t₁ t₂ ht
  let φ₂ := MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin D₂.card)) (Algebra.ofId ℚ k)
  refine ⟨φ₂ a₀, φ₂ b₀, ?_⟩; have hmap := congrArg φ₂ h₀
  rwa [map_mul, map_mul, ← youngSymmetrizerOver_def, mapAlgHom_mapDomain,
    ← youngSymmetrizerOver_def] at hmap
end TauCeti.YoungTableau

namespace RepresentationTheory.Symmetric
open TauCeti
/-- **Subtableau factorization of Young symmetrizers** (partition-indexed, over a ring $R$). -/
theorem exists_youngSymmetrizer_partition_eq_mul_mapDomain_mul {R : Type*} [CommRing R]
    {n m : ℕ} (μ : n.Partition) (lam : m.Partition)
    (hD : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam) (e : Fin n ↪ Fin m)
    (tμ : YoungTableau (YoungDiagram.ofPartition μ))
    (tlam : YoungTableau (YoungDiagram.ofPartition lam))
    (ht : ∀ c (hc : c ∈ YoungDiagram.ofPartition μ),
      finCongr (YoungDiagram.card_ofPartition lam)
        (tlam ⟨c, ((YoungDiagram.ofPartition lam).mem_cells c).mpr (hD hc)⟩) =
      e (finCongr (YoungDiagram.card_ofPartition μ)
        (tμ ⟨c, ((YoungDiagram.ofPartition μ).mem_cells c).mpr hc⟩))) :
    ∃ a b : MonoidAlgebra R (Equiv.Perm (Fin m)),
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
          (YoungTableau.youngSymmetrizer (R := R) tlam) =
        a * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e)
          (MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
            (YoungTableau.youngSymmetrizer (R := R) tμ)) * b := by
  let cmu := (finCongr (YoungDiagram.card_ofPartition μ)).toEmbedding
  let clam := (finCongr (YoungDiagram.card_ofPartition lam).symm).toEmbedding
  let e' := (cmu.trans e).trans clam
  have ht' : ∀ c (hc : c ∈ YoungDiagram.ofPartition μ),
      tlam ⟨c, ((YoungDiagram.ofPartition lam).mem_cells c).mpr (hD hc)⟩ =
        e' (tμ ⟨c, ((YoungDiagram.ofPartition μ).mem_cells c).mpr hc⟩) := fun c hc ↦
    (finCongr (YoungDiagram.card_ofPartition lam)).injective
      (by simpa [e', cmu, clam] using ht c hc)
  obtain ⟨a₀, b₀, h₀⟩ := YoungTableau.exists_youngSymmetrizer_eq_mul_mapDomain_mul
    (R := R) hD e' tμ tlam ht'
  let Φlam := MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
  refine ⟨Φlam a₀, Φlam b₀, ?_⟩; rw [h₀, map_mul, map_mul]; congr 2
  have hhom : ∀ σ : Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card),
      (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
        (Equiv.Perm.embedOfEmbedding e' σ) = Equiv.Perm.embedOfEmbedding e
        ((finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom σ) := fun σ ↦ by
    ext x; by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx; let j := (finCongr (YoungDiagram.card_ofPartition μ)).symm i
      rw [show i = finCongr (YoungDiagram.card_ofPartition μ) j by simp [j]]
      change Fin.val ((finCongr (YoungDiagram.card_ofPartition lam))
        (Equiv.Perm.embedOfEmbedding e' σ (e' j))) = _
      rw [Equiv.Perm.embedOfEmbedding_apply_image]; simp [e', cmu, clam]
    · have hx' : (finCongr (YoungDiagram.card_ofPartition lam)).symm x ∉ Set.range e' := by
        rintro ⟨j, hj⟩; refine hx ⟨finCongr (YoungDiagram.card_ofPartition μ) j, ?_⟩
        simpa [e', cmu, clam] using congrArg (finCongr (YoungDiagram.card_ofPartition lam)) hj
      change Fin.val ((finCongr (YoungDiagram.card_ofPartition lam))
        (Equiv.Perm.embedOfEmbedding e' σ
          ((finCongr (YoungDiagram.card_ofPartition lam)).symm x))) = _
      rw [Equiv.Perm.embedOfEmbedding_apply_of_notMem _ _ hx',
        Equiv.Perm.embedOfEmbedding_apply_of_notMem _ _ hx]; simp
  induction YoungTableau.youngSymmetrizer (R := R) tμ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single _ _ => simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.domCongr_single, hhom]

/-- Scalar-extended partition-indexed subtableau factorization over a char-zero field $k$. -/
theorem exists_youngSymmetrizerOver_partition_eq_mul_mapDomain_mul
    (k : Type*) [Field k] [CharZero k] {n m : ℕ} (μ : n.Partition) (lam : m.Partition)
    (hD : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam) (e : Fin n ↪ Fin m)
    (tμ : YoungTableau (YoungDiagram.ofPartition μ))
    (tlam : YoungTableau (YoungDiagram.ofPartition lam))
    (ht : ∀ c (hc : c ∈ YoungDiagram.ofPartition μ),
      finCongr (YoungDiagram.card_ofPartition lam)
        (tlam ⟨c, ((YoungDiagram.ofPartition lam).mem_cells c).mpr (hD hc)⟩) =
      e (finCongr (YoungDiagram.card_ofPartition μ)
        (tμ ⟨c, ((YoungDiagram.ofPartition μ).mem_cells c).mpr hc⟩))) :
    ∃ a b : MonoidAlgebra k (Equiv.Perm (Fin m)),
      MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
          (YoungTableau.youngSymmetrizerOver k tlam) =
        a * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e)
          (MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
            (YoungTableau.youngSymmetrizerOver k tμ)) * b := by
  obtain ⟨a₀, b₀, h₀⟩ := exists_youngSymmetrizer_partition_eq_mul_mapDomain_mul (R := ℚ)
    μ lam hD e tμ tlam ht
  let ψm := MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin m)) (Algebra.ofId ℚ k)
  have hdom : ∀ {N : ℕ} (D : YoungDiagram) (hN : D.card = N) (t : YoungTableau D),
      MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin N)) (Algebra.ofId ℚ k)
        (MonoidAlgebra.domCongr ℚ ℚ (finCongr hN).permCongrHom
          (YoungTableau.youngSymmetrizer (R := ℚ) t)) = MonoidAlgebra.domCongr k k
        (finCongr hN).permCongrHom (YoungTableau.youngSymmetrizerOver k t) := fun D hN t ↦ by
    ext σ; rw [MonoidAlgebra.coeff_mapAlgHom, MonoidAlgebra.coeff_domCongr,
      MonoidAlgebra.coeff_domCongr, YoungTableau.youngSymmetrizerOver_coeff]; rfl
  refine ⟨ψm a₀, ψm b₀, ?_⟩; have hmap := congrArg ψm h₀
  rwa [map_mul, map_mul, hdom, mapAlgHom_mapDomain, hdom] at hmap

private theorem eq_zero_of_forall_asAlgebraHom_spechtModule_eq_zero {m : ℕ}
    {z : MonoidAlgebra ℚ (Equiv.Perm (Fin m))}
    (hz : ∀ ν : m.Partition, Representation.asAlgebraHom (spechtModule (R := ℚ) ν).ρ z = 0) :
    z = 0 := by
  have hz_iso : ∑ ν : m.Partition, z * centralIdempotent ℚ ν = 0 := by
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    let e := (finCongr (YoungDiagram.card_ofPartition ν)).permCongrHom
    let φ := MonoidAlgebra.domCongr ℚ ℚ e
    let H : Submodule ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin m))) :=
      { carrier := {x | z * x = 0}, zero_mem' := mul_zero z
        add_mem' := fun {a b} ha hb ↦ by change z * (a + b) = 0; rw [mul_add, ha, hb, add_zero]
        smul_mem' := fun r {a} ha ↦ by change z * (r • a) = 0; rw [mul_smul_comm, ha, smul_zero] }
    have hmem : centralIdempotent ℚ ν ∈ isotypicIdeal ℚ ν := Submodule.mem_span_singleton_self _
    rw [isotypicIdeal_def, ← iSup_spechtIdealOver_eq_span_centralIdempotent] at hmem
    refine Submodule.iSup_induction _ (motive := fun x ↦ x ∈ H) hmem
      (fun t x hx ↦ ?_) H.zero_mem (fun _ _ ha hb ↦ H.add_mem ha hb)
    obtain ⟨a, ha⟩ := (mem_spechtIdealOver_iff ℚ t.toTableau _).mp
      ((mem_domCongrIdeal_iff ℚ e _ x).mp hx)
    have hy0 : φ.symm x ∈ YoungTableau.spechtIdeal t.toTableau := by
      rw [← ha, show YoungTableau.youngSymmetrizerOver ℚ t.toTableau =
        YoungTableau.youngSymmetrizer (R := ℚ) t.toTableau from by ext; simp]
      exact (YoungTableau.spechtIdeal t.toTableau).smul_mem a
        (YoungTableau.youngSymmetrizer_mem_spechtIdeal t.toTableau)
    have hθ := (YoungTableau.spechtIdealEquivSpechtSubrepresentation
      t.toTableau).toIntertwiningMap.apply_asAlgebraHom (φ.symm z) ⟨φ.symm x, hy0⟩
    rw [show Representation.asAlgebraHom (spechtSubrepresentation (R := ℚ)
        (YoungDiagram.ofPartition ν)).toRepresentation (φ.symm z) = 0 from by
      rw [show φ.symm z = MonoidAlgebra.domCongr ℚ ℚ e.symm z from rfl,
        Representation.asAlgebraHom_domCongr]; exact hz ν, LinearMap.zero_apply] at hθ
    have hmul := congrArg (fun u : YoungTableau.spechtIdeal t.toTableau ↦ φ u.val)
      ((YoungTableau.spechtIdealEquivSpechtSubrepresentation t.toTableau).injective
        (hθ.trans (map_zero _).symm))
    change φ ((YoungTableau.spechtIdealRep t.toTableau).ρ.asAlgebraHom (φ.symm z) _) = _ at hmul
    rw [spechtIdealRep_asAlgebraHom_coe, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, ZeroMemClass.coe_zero, map_zero] at hmul; exact hmul
  rw [← Finset.mul_sum, sum_centralIdempotent_eq_one, mul_one] at hz_iso; exact hz_iso

private theorem centralIdempotent_rat_mul_mapDomain_finCastSuccHom_eq_zero {n : ℕ}
    (μ : n.Partition) (lam : (n + 1).Partition)
    (hD : ¬ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam) :
    centralIdempotent ℚ lam * MonoidAlgebra.mapDomain (Equiv.Perm.finCastSuccHom n)
      (centralIdempotent ℚ μ) = 0 := by
  refine eq_zero_of_forall_asAlgebraHom_spechtModule_eq_zero fun ν ↦ ?_
  rw [map_mul, centralIdempotent_eq_spechtCentralIdempotent,
    asAlgebraHom_spechtCentralIdempotent_spechtModule]
  by_cases hν : lam = ν
  · subst hν; rw [ite_eq_left rfl, Module.End.mul_eq_comp, LinearMap.id_comp,
      Representation.asAlgebraHom_def, MonoidAlgebra.lift_mapDomain,
      ← Representation.asAlgebraHom_def]
    obtain ⟨iso⟩ := nonempty_iso_res_spechtModule_finCastSuccHom lam
    let X := (Action.res (FGModuleCat ℚ) (Equiv.Perm.finCastSuccHom n)).obj
      (spechtModule (R := ℚ) lam)
    let e := FDRep.isoToLinearEquiv iso; refine LinearMap.ext fun v ↦ ?_
    let S := Representation.directSum fun θ : {θ : n.Partition //
      YoungDiagram.ofPartition θ ≤ YoungDiagram.ofPartition lam} ↦ (spechtModule (R := ℚ) θ.val).ρ
    have hinter : ∀ (a : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (w : X),
        e (Representation.asAlgebraHom (FDRep.ρ X) a w) =
          Representation.asAlgebraHom (FDRep.of S).ρ a (e w) := fun a w ↦ by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | single g _ =>
        simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul]; congr 1
        simpa [e, S, LinearEquiv.conj_apply] using
          (LinearMap.congr_fun (FDRep.Iso.conj_ρ iso g) (e w)).symm
    have hdir : ∀ (a : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (θ : {θ : n.Partition //
        YoungDiagram.ofPartition θ ≤ YoungDiagram.ofPartition lam})
        (u : spechtModule (R := ℚ) θ.val), Representation.asAlgebraHom S a (DirectSum.of _ θ u) =
          DirectSum.of _ θ (Representation.asAlgebraHom (spechtModule (R := ℚ) θ.val).ρ a u) := by
      intro a θ u; induction a using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
      | single g r =>
        simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, S,
          Representation.directSum_apply, DirectSum.lmap_of]
        exact ((DirectSum.lof ℚ _ (fun θ : {θ : n.Partition // YoungDiagram.ofPartition θ ≤
          YoungDiagram.ofPartition lam} ↦ spechtModule (R := ℚ) θ.val) θ).map_smul r
          ((spechtModule (R := ℚ) θ.val).ρ g u)).symm
    have hzero : Representation.asAlgebraHom (FDRep.of S).ρ (centralIdempotent ℚ μ) (e v) = 0 := by
      rw [FDRep.of_ρ']; induction e v using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
      | of θ u =>
        rw [hdir, centralIdempotent_eq_spechtCentralIdempotent,
          asAlgebraHom_spechtCentralIdempotent_spechtModule,
          ite_eq_right (fun (h : μ = θ.val) ↦ hD (h ▸ θ.property)), LinearMap.zero_apply, map_zero]
    exact e.injective ((hinter (centralIdempotent ℚ μ) v).trans (hzero.trans (map_zero e).symm))
  · rw [ite_eq_right hν, Module.End.mul_eq_comp, LinearMap.zero_comp]

private theorem centralIdempotent_rat_mul_mapDomain_centralIdempotent_eq_zero {n : ℕ}
    (μ : n.Partition) : ∀ (d : ℕ) (lam : (n + d).Partition),
    ¬ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam →
    ∀ (e : Fin n ↪ Fin (n + d)), centralIdempotent ℚ lam *
      MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e) (centralIdempotent ℚ μ) = 0 := by
  have hconj : ∀ {m : ℕ} (lam : m.Partition) (e₁ e₂ : Fin n ↪ Fin m),
      centralIdempotent ℚ lam * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₁)
        (centralIdempotent ℚ μ) = 0 → centralIdempotent ℚ lam *
      MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₂) (centralIdempotent ℚ μ) = 0 := by
    intro m lam e₁ e₂ h; obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_conj_embedOfEmbedding e₁ e₂
    have hmap : MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₂) (centralIdempotent ℚ μ) =
        MonoidAlgebra.single τ 1 * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₁)
          (centralIdempotent ℚ μ) * MonoidAlgebra.single τ⁻¹ 1 := by
      induction centralIdempotent ℚ μ using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ hx hy => simp [MonoidAlgebra.mapDomain_add, mul_add, add_mul, hx, hy]
      | single σ _ => simp [hτ σ]
    rw [hmap, ← mul_assoc, ← mul_assoc, ← centralIdempotent_comm ℚ lam (MonoidAlgebra.single τ 1),
      mul_assoc, mul_assoc, ← mul_assoc (centralIdempotent ℚ lam), h, zero_mul, mul_zero]
  intro d; induction d with
  | zero =>
    intro lam hD e; let e₀ : Fin n ↪ Fin (n + 0) := Fin.castAddEmb 0; refine hconj lam e₀ e ?_
    have he₀ : Equiv.Perm.embedOfEmbedding e₀ = MonoidHom.id _ := by
      ext σ x; change Fin.val (Equiv.Perm.embedOfEmbedding e₀ σ (e₀ ⟨x.val, x.isLt⟩)) = _
      rw [Equiv.Perm.embedOfEmbedding_apply_image]; rfl
    rw [he₀, MonoidHom.coe_id, MonoidAlgebra.mapDomain_id]
    exact centralIdempotent_mul_of_ne ℚ fun hne ↦ hD (by subst hne; exact le_rfl)
  | succ d ih =>
    intro lam hD e; let e₁ : Fin n ↪ Fin (n + d) := Fin.castAddEmb d
    let e₂ : Fin n ↪ Fin (n + d + 1) := e₁.trans Fin.castSuccEmb; refine hconj lam e₂ e ?_
    have he₂ : MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₂) (centralIdempotent ℚ μ) =
        MonoidAlgebra.mapDomain (Equiv.Perm.finCastSuccHom (n + d))
          (MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₁) (centralIdempotent ℚ μ)) := by
      rw [← Equiv.Perm.embedOfEmbedding_castSuccEmb (n + d), ← Equiv.Perm.embedOfEmbedding_trans]
      induction centralIdempotent ℚ μ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp only [MonoidAlgebra.mapDomain_add, hx, hy] | single => simp
    have hsplit : MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₁)
        (centralIdempotent ℚ μ) = ∑ κ : (n + d).Partition, centralIdempotent ℚ κ *
        MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e₁) (centralIdempotent ℚ μ) := by
      rw [← Finset.sum_mul, sum_centralIdempotent_eq_one, one_mul]
    rw [he₂, hsplit, show (MonoidAlgebra.mapDomain (Equiv.Perm.finCastSuccHom (n + d)) :
        MonoidAlgebra ℚ _ → MonoidAlgebra ℚ _) = MonoidAlgebra.mapDomainRingHom ℚ _ from rfl,
      map_sum, Finset.mul_sum]; refine Finset.sum_eq_zero fun κ _ ↦ ?_
    by_cases hκ : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition κ
    · rw [map_mul, ← mul_assoc]; exact (congrArg (· * _)
        (centralIdempotent_rat_mul_mapDomain_finCastSuccHom_eq_zero κ lam
          (fun h ↦ hD (hκ.trans h)))).trans (zero_mul _)
    · rw [ih κ hκ e₁, map_zero, mul_zero]

/-- **Iterated branching orthogonality for primitive central idempotents**: if
$D(\mu) \not\subseteq D(\lambda)$, then $e_\lambda \cdot e_*(e_\mu) = 0$ in $k[S_m]$. -/
theorem centralIdempotent_mul_mapDomain_centralIdempotent_eq_zero (k : Type*) [Field k]
    [CharZero k] {n m : ℕ} (μ : n.Partition) (lam : m.Partition)
    (hD : ¬ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam) (e : Fin n ↪ Fin m) :
    centralIdempotent k lam * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e)
        (centralIdempotent k μ) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
    (by simpa using Fintype.card_le_of_injective e e.injective : n ≤ m)
  have hQ := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin (n + d))) (Algebra.ofId ℚ k))
    (centralIdempotent_rat_mul_mapDomain_centralIdempotent_eq_zero μ d lam hD e)
  rwa [map_mul, map_zero, centralIdempotent_eq_spechtCentralIdempotent,
    centralIdempotent_eq_spechtCentralIdempotent, map_spechtCentralIdempotent, mapAlgHom_mapDomain,
    map_spechtCentralIdempotent, ← centralIdempotent_eq_spechtCentralIdempotent,
    ← centralIdempotent_eq_spechtCentralIdempotent] at hQ

/-- **Iterated branching orthogonality for central character elements**: if
$D(\mu) \not\subseteq D(\lambda)$, then $\omega_\lambda \cdot e_*(\omega_\mu) = 0$ in $k[S_m]$. -/
theorem centralCharElement_mul_mapDomain_centralCharElement_eq_zero (k : Type*) [Field k]
    [CharZero k] {n m : ℕ} (μ : n.Partition) (lam : m.Partition)
    (hD : ¬ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam) (e : Fin n ↪ Fin m) :
    centralCharElement k lam * MonoidAlgebra.mapDomain (Equiv.Perm.embedOfEmbedding e)
        (centralCharElement k μ) = 0 := by
  rw [centralCharElement_eq_smul_centralIdempotent k lam,
    centralCharElement_eq_smul_centralIdempotent k μ, MonoidAlgebra.mapDomain_smul, smul_mul_assoc,
    mul_smul_comm, centralIdempotent_mul_mapDomain_centralIdempotent_eq_zero k μ lam hD e,
    smul_zero, smul_zero]

/-! ### Exponential Lower Bound for Square-Partition Specht Degrees -/

/-- **Exponential lower bound for square-partition Specht degrees**: if $q > 0$ and $e^2 q < m$,
then $q^{m^2} < f^{(m^m)}$. -/
theorem real_pow_lt_finrank_spechtModule_square {q : ℝ} (hq : 0 < q) {m : ℕ}
    (hm : Real.exp 2 * q < (m : ℝ)) :
    q ^ (m ^ 2) < (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.square m)) : ℝ) := by
  have hm_pos : 0 < m := Nat.cast_pos.mp ((mul_pos (Real.exp_pos 2) hq).trans hm)
  have h2e : 2 * Real.exp 1 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact mul_lt_mul_of_pos_right (lt_trans (by norm_num) Real.exp_one_gt_d9) (Real.exp_pos 1)
  have hmq : 2 * (m : ℝ) * q < (m : ℝ) ^ 2 / Real.exp 1 := by
    have h1 : 2 * Real.exp 1 * q < (m : ℝ) := (mul_lt_mul_of_pos_right h2e hq).trans hm
    rw [lt_div_iff₀ (Real.exp_pos 1)]; nlinarith [show (0 : ℝ) < m from Nat.cast_pos.mpr hm_pos]
  set N : ℕ := m * m; have hN_pos : 0 < N := Nat.mul_pos hm_pos hm_pos
  have hpow : (2 * (m : ℝ) * q) ^ N < ((N : ℝ) / Real.exp 1) ^ N :=
    pow_lt_pow_left₀ (by simpa [N, sq, Nat.cast_mul] using hmq) (by positivity) hN_pos.ne'
  have hstir : ((N : ℝ) / Real.exp 1) ^ N ≤ (N.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
    rw [← mul_one (N : ℝ), Real.exp_natCast_mul, mul_one, div_le_iff₀
        (by positivity), mul_comm] at h
    rwa [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) N)]
  have hhook : (N.factorial : ℝ) ≤
      (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.square m)) : ℝ) *
        (2 * (m : ℝ)) ^ N := by
    have hhl := finrank_spechtModule_mul_prod_hookLength (Nat.Partition.square m)
    have hprod : (∏ c ∈ (YoungDiagram.rect m m).cells,
        (YoungDiagram.rect m m).hookLength c) ≤ (2 * m) ^ N := by
      refine (Finset.prod_le_prod fun c hc ↦
        (YoungDiagram.hookLength_rectangle_le hc).trans_eq (two_mul m).symm).trans_eq ?_
      rw [Finset.prod_const]; congr 1; exact YoungDiagram.card_rect m m
    rw [← Nat.Partition.ofPartition_square] at hprod
    exact_mod_cast (by rw [← hhl]; exact Nat.mul_le_mul_left _ hprod :
      N.factorial ≤ Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.square m)) * (2 * m) ^ N)
  rw [show m ^ 2 = N from sq m]
  exact lt_of_mul_lt_mul_right
    (by rw [← mul_pow, mul_comm]; exact (hpow.trans_le hstir).trans_le hhook) (by positivity)

/-- Squared-threshold form: $q > 0$ and $e^4 q^2 < m^2$ imply $q^{m^2} < f^{(m^m)}$. -/
theorem real_pow_lt_finrank_spechtModule_square_of_sq_gt {q : ℝ} (hq : 0 < q) {m : ℕ}
    (hm : Real.exp 4 * q ^ 2 < ((m ^ 2 : ℕ) : ℝ)) :
    q ^ (m ^ 2) < (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.square m)) : ℝ) := by
  exact real_pow_lt_finrank_spechtModule_square hq (lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg m)
    (by rw [mul_pow, sq (Real.exp 2), ← Real.exp_add, show (2 : ℝ) + 2 = 4 by norm_num]
        simpa using hm))

/-- For every $q > 0$, there exists $m > 0$ with $q^{m^2} < f^{(m^m)}$. -/
theorem exists_pow_lt_finrank_spechtModule_square {q : ℝ} (hq : 0 < q) :
    ∃ m : ℕ, 0 < m ∧
      q ^ (m ^ 2) < (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.square m)) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp 2 * q)
  exact ⟨m, Nat.cast_pos.mp ((mul_pos (Real.exp_pos 2) hq).trans hm),
    real_pow_lt_finrank_spechtModule_square hq hm⟩

/-! ### Concrete Hook, Square-Degree, and Branching Orthogonality Witnesses -/
end RepresentationTheory.Symmetric

namespace Nat.Partition
/-- Concrete positive hook-region witness: $(2^2) \in H(2, 2)$. -/
theorem memHook_two_two_square_two : (square 2).MemHook 2 2 := by simp
/-- Concrete negative hook-region witness: $(2^2) \notin H(1, 1)$. -/
theorem not_memHook_one_one_square_two : ¬ (square 2).MemHook 1 1 := by simp
end Nat.Partition

namespace RepresentationTheory.Symmetric
open TauCeti
/-- Concrete square-Specht degree witness: $f^{(2, 2)} = 2$. -/
theorem finrank_spechtModule_square_two :
    Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.square 2)) = 2 := by
  have hrow : (YoungDiagram.rect 2 2).rowLens = [2, 2] := by
    rw [show YoungDiagram.rect 2 2 = YoungDiagram.ofRowLens [2, 2] (by decide) from by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_rect,
        YoungDiagram.mem_ofRowLens]; rcases i with _ | _ | i <;> simp,
      YoungDiagram.rowLens_ofRowLens_eq_self]; simp
  have hsort : (Nat.Partition.square 2).parts.sort (· ≥ ·) = [2, 2] := by
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts, Nat.Partition.ofPartition_square, hrow]
  have h4 := Nat.Partition.finrank_spechtModule_four (Nat.Partition.square 2)
  rwa [hsort] at h4

/-- Concrete negative diagram containment witness: $D((2)) \not\le D((1, 1, 1))$. -/
theorem not_ofPartition_indiscrete_two_le_ones_three :
    ¬ YoungDiagram.ofPartition (Nat.Partition.indiscrete 2) ≤
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3) := by
  intro hle; have hrow := YoungDiagram.rowLen_le_of_le hle 0
  have hrep : (TauCeti.Nat.Partition.ones 3).parts.sort (· ≥ ·) = List.replicate 3 1 :=
    List.eq_replicate_iff.mpr ⟨by simp [TauCeti.Nat.Partition.ones_parts], fun x hx ↦
      Multiset.eq_of_mem_replicate (by
        rwa [← TauCeti.Nat.Partition.ones_parts, ← Multiset.mem_sort (· ≥ ·)])⟩
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
    Nat.Partition.indiscrete_parts (by omega : 2 ≠ 0), hrep] at hrow
  simp at hrow

/-- Concrete branching orthogonality witness in $k[S_3]$:
$e_{(1,1,1)} \cdot \iota_{2,*}(e_{(2)}) = 0$. -/
theorem centralIdempotent_ones_three_mul_indiscrete_two_eq_zero (k : Type*) [Field k] [CharZero k] :
    centralIdempotent k (TauCeti.Nat.Partition.ones 3) *
        MonoidAlgebra.mapDomain (Equiv.Perm.finCastSuccHom 2)
          (centralIdempotent k (Nat.Partition.indiscrete 2)) = 0 := by
  rw [← Equiv.Perm.embedOfEmbedding_castSuccEmb 2]
  exact centralIdempotent_mul_mapDomain_centralIdempotent_eq_zero k
    (Nat.Partition.indiscrete 2) (TauCeti.Nat.Partition.ones 3)
    not_ofPartition_indiscrete_two_le_ones_three Fin.castSuccEmb
end RepresentationTheory.Symmetric

section CompatShims
-- Compat shim (since := "2026-11-23")
/-- Compat shim for `RepresentationTheory.Symmetric.centralCharElement`. -/
@[reducible] alias TauCeti.centralCharElement := RepresentationTheory.Symmetric.centralCharElement
alias TauCeti.centralCharElement_def := RepresentationTheory.Symmetric.centralCharElement_def
alias TauCeti.centralCharElement_coeff := RepresentationTheory.Symmetric.centralCharElement_coeff
alias TauCeti.map_centralCharElement := RepresentationTheory.Symmetric.map_centralCharElement
/-- Compat shim for `RepresentationTheory.Symmetric.centralIdempotent`. -/
@[reducible] alias TauCeti.centralIdempotent := RepresentationTheory.Symmetric.centralIdempotent
private theorem RepresentationTheory.Symmetric.centralIdempotent_def_shim (k : Type*) [Field k]
    {n : ℕ} (μ : n.Partition) :
    TauCeti.centralIdempotent k μ =
      ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : k) / (n.factorial : k)) •
        TauCeti.centralCharElement k μ :=
  RepresentationTheory.Symmetric.centralIdempotent_def k μ
alias TauCeti.centralIdempotent_def := RepresentationTheory.Symmetric.centralIdempotent_def_shim
alias TauCeti.centralIdempotent_coeff := RepresentationTheory.Symmetric.centralIdempotent_coeff
alias TauCeti.centralIdempotent_eq_spechtCentralIdempotent :=
  RepresentationTheory.Symmetric.centralIdempotent_eq_spechtCentralIdempotent
alias TauCeti.centralCharElement_eq_smul_centralIdempotent :=
  RepresentationTheory.Symmetric.centralCharElement_eq_smul_centralIdempotent
alias TauCeti.centralIdempotent_comm := RepresentationTheory.Symmetric.centralIdempotent_comm
alias TauCeti.centralCharElement_comm := RepresentationTheory.Symmetric.centralCharElement_comm
alias TauCeti.centralIdempotent_mul_self :=
  RepresentationTheory.Symmetric.centralIdempotent_mul_self
alias TauCeti.centralIdempotent_mul_of_ne :=
  RepresentationTheory.Symmetric.centralIdempotent_mul_of_ne
alias TauCeti.sum_centralIdempotent_eq_one :=
  RepresentationTheory.Symmetric.sum_centralIdempotent_eq_one
alias TauCeti.centralIdempotent_shapePartition_mul_youngSymmetrizerOver :=
  RepresentationTheory.Symmetric.centralIdempotent_shapePartition_mul_youngSymmetrizerOver
alias TauCeti.centralIdempotent_mul_youngSymmetrizerOver_of_ne_shapePartition :=
  RepresentationTheory.Symmetric.centralIdempotent_mul_youngSymmetrizerOver_of_ne_shapePartition
alias TauCeti.centralIdempotent_mul_youngSymmetrizerOver :=
  RepresentationTheory.Symmetric.centralIdempotent_mul_youngSymmetrizerOver
alias TauCeti.centralIdempotent_mul_youngSymmetrizerOver_of_ne :=
  RepresentationTheory.Symmetric.centralIdempotent_mul_youngSymmetrizerOver_of_ne
/-- Compat shim for `RepresentationTheory.Symmetric.spechtIdealOver`. -/
@[reducible] alias TauCeti.spechtIdealOver := RepresentationTheory.Symmetric.spechtIdealOver
alias TauCeti.spechtIdealOver_def := RepresentationTheory.Symmetric.spechtIdealOver_def
alias TauCeti.mem_spechtIdealOver_iff := RepresentationTheory.Symmetric.mem_spechtIdealOver_iff
alias TauCeti.spechtIdealOver_le_iff := RepresentationTheory.Symmetric.spechtIdealOver_le_iff
alias TauCeti.youngSymmetrizerOver_mem_spechtIdealOver :=
  RepresentationTheory.Symmetric.youngSymmetrizerOver_mem_spechtIdealOver
alias TauCeti.youngSymmetrizerOver_ne_zero :=
  RepresentationTheory.Symmetric.youngSymmetrizerOver_ne_zero
alias TauCeti.spechtIdealOver_ne_bot := RepresentationTheory.Symmetric.spechtIdealOver_ne_bot
alias TauCeti.isAtom_spechtIdealOver := RepresentationTheory.Symmetric.isAtom_spechtIdealOver
alias TauCeti.isSimpleModule_spechtIdealOver :=
  RepresentationTheory.Symmetric.isSimpleModule_spechtIdealOver
alias TauCeti.finrank_spechtIdealOver := RepresentationTheory.Symmetric.finrank_spechtIdealOver
alias TauCeti.finrank_spechtIdealOver_ofPartition :=
  RepresentationTheory.Symmetric.finrank_spechtIdealOver_ofPartition
alias TauCeti.iSupIndep_spechtIdealOver_shape :=
  RepresentationTheory.Symmetric.iSupIndep_spechtIdealOver_shape
alias TauCeti.iSupIndep_spechtIdealOver := RepresentationTheory.Symmetric.iSupIndep_spechtIdealOver
/-- Compat shim for `RepresentationTheory.Symmetric.isotypicIdeal`. -/
@[reducible] alias TauCeti.isotypicIdeal := RepresentationTheory.Symmetric.isotypicIdeal
alias TauCeti.isotypicIdeal_def := RepresentationTheory.Symmetric.isotypicIdeal_def
alias TauCeti.mem_isotypicIdeal_iff := RepresentationTheory.Symmetric.mem_isotypicIdeal_iff
alias TauCeti.isotypicIdeal_eq_span_centralCharElement :=
  RepresentationTheory.Symmetric.isotypicIdeal_eq_span_centralCharElement
alias TauCeti.iSupIndep_isotypicIdeal := RepresentationTheory.Symmetric.iSupIndep_isotypicIdeal
alias TauCeti.iSup_isotypicIdeal_eq_top := RepresentationTheory.Symmetric.iSup_isotypicIdeal_eq_top
alias TauCeti.finrank_isotypicIdeal := RepresentationTheory.Symmetric.finrank_isotypicIdeal
alias TauCeti.iSup_spechtIdealOver_shape_eq_span_centralIdempotent :=
  RepresentationTheory.Symmetric.iSup_spechtIdealOver_shape_eq_span_centralIdempotent
/-- Compat shim for `RepresentationTheory.Symmetric.domCongrIdeal`. -/
@[reducible] alias TauCeti.domCongrIdeal := RepresentationTheory.Symmetric.domCongrIdeal
private theorem RepresentationTheory.Symmetric.mem_domCongrIdeal_iff_shim (k : Type*)
    [CommSemiring k] {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (I : Submodule (MonoidAlgebra k G₁) (MonoidAlgebra k G₁)) (y : MonoidAlgebra k G₂) :
    y ∈ TauCeti.domCongrIdeal k e I ↔ (MonoidAlgebra.domCongr k k e).symm y ∈ I :=
  RepresentationTheory.Symmetric.mem_domCongrIdeal_iff k e I y
alias TauCeti.mem_domCongrIdeal_iff := RepresentationTheory.Symmetric.mem_domCongrIdeal_iff_shim
alias TauCeti.iSup_spechtIdealOver_eq_span_centralIdempotent :=
  RepresentationTheory.Symmetric.iSup_spechtIdealOver_eq_span_centralIdempotent
alias TauCeti.iSup_spechtIdealOver_eq_span_centralCharElement :=
  RepresentationTheory.Symmetric.iSup_spechtIdealOver_eq_span_centralCharElement
alias TauCeti.exists_youngSymmetrizer_partition_eq_mul_mapDomain_mul :=
  RepresentationTheory.Symmetric.exists_youngSymmetrizer_partition_eq_mul_mapDomain_mul
alias TauCeti.exists_youngSymmetrizerOver_partition_eq_mul_mapDomain_mul :=
  RepresentationTheory.Symmetric.exists_youngSymmetrizerOver_partition_eq_mul_mapDomain_mul
alias TauCeti.centralIdempotent_mul_mapDomain_centralIdempotent_eq_zero :=
  RepresentationTheory.Symmetric.centralIdempotent_mul_mapDomain_centralIdempotent_eq_zero
alias TauCeti.centralCharElement_mul_mapDomain_centralCharElement_eq_zero :=
  RepresentationTheory.Symmetric.centralCharElement_mul_mapDomain_centralCharElement_eq_zero
alias TauCeti.real_pow_lt_finrank_spechtModule_square :=
  RepresentationTheory.Symmetric.real_pow_lt_finrank_spechtModule_square
alias TauCeti.real_pow_lt_finrank_spechtModule_square_of_sq_gt :=
  RepresentationTheory.Symmetric.real_pow_lt_finrank_spechtModule_square_of_sq_gt
alias TauCeti.exists_pow_lt_finrank_spechtModule_square :=
  RepresentationTheory.Symmetric.exists_pow_lt_finrank_spechtModule_square
alias TauCeti.finrank_spechtModule_square_two :=
  RepresentationTheory.Symmetric.finrank_spechtModule_square_two
alias TauCeti.not_ofPartition_indiscrete_two_le_ones_three :=
  RepresentationTheory.Symmetric.not_ofPartition_indiscrete_two_le_ones_three
alias TauCeti.centralIdempotent_ones_three_mul_indiscrete_two_eq_zero :=
  RepresentationTheory.Symmetric.centralIdempotent_ones_three_mul_indiscrete_two_eq_zero
/-- Compat shim for `RepresentationTheory.Symmetric.instModuleFiniteSpechtIdealOver`. -/
alias TauCeti.instModuleFiniteSpechtIdealOver :=
  RepresentationTheory.Symmetric.instModuleFiniteSpechtIdealOver
/-- Compat shim for `RepresentationTheory.Symmetric.instModuleFiniteIsotypicIdeal`. -/
alias TauCeti.instModuleFiniteIsotypicIdeal :=
  RepresentationTheory.Symmetric.instModuleFiniteIsotypicIdeal
end CompatShims
