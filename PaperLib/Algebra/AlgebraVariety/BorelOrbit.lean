module

public import PaperLib.Algebra.AlgebraVariety.Degeneration
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Borel Saturation, Non-Degeneration Criteria, and Twisted Centers in Algebra Varieties

Theory of Borel subgroup saturations, Grunewald–O'Halloran non-degeneration criteria, and
twisted-center dimension semicontinuity on finite-dimensional algebra varieties `AlgStruct K n`:
1. **Borel subgroups**: `lowerBorelGL R n` in `GL (Fin n) R` (closed under multiplication and
   inversion via `Matrix.BlockTriangular`) alongside canonical `TauCeti.upperTriangularGroup`.
2. **Bott–Samelson `GL_n` Borel saturation & Grunewald–O'Halloran's Borel lemma**: Over
   `[IsAlgClosed K]`, rational `GL (Fin n) K`-saturations of Zariski-closed Borel-stable sets are
   Zariski-closed via Bott–Samelson induction along minimal lower-parabolic subgroups, giving
   non-degeneration criteria for `lowerBorelGL`, `TauCeti.upperTriangularGroup`, and
   `IsBorelOverAlgClosed`.
3. **Twisted center `Z_ξ(A)` and semicontinuity**: `twistedCenter R ξ A`, `twistedCenterEquivKer`,
   Zariski-closedness of upper level sets, degeneration semicontinuity, and comm/anticomm loci.
4. **Concrete witnesses**: Separation on `heisenbergStruct K` and `rankOneProdStruct K`.

## Main declarations

- `lowerBorelGL`, `mem_lowerBorelGL_iff`, `isClosed_affineZariski_glAction_of_lowerBorelStable`,
  `isClosed_affineZariski_glAction_of_upperBorelStable`,
  `isZariskiClosed_glSaturation_of_lowerBorelStable`,
  `isZariskiClosed_glSaturation_of_upperBorelStable`,
  `exists_isomorphic_mem_of_degeneratesTo_of_lowerBorelStable`,
  `not_degeneratesTo_of_lowerBorelStable`,
  `exists_isomorphic_mem_of_degeneratesTo_of_upperBorelStable`,
  `not_degeneratesTo_of_upperBorelStable`,
  `exists_isomorphic_mem_of_degeneratesTo_of_isBorelOverAlgClosed`
- `twistedCenter`, `mem_twistedCenter_iff`, `twistedCenterLinearEquivOfAlgEquiv`,
  `finrank_twistedCenter_eq_of_isomorphic`, `twistedCenterSystemMatrix`, `twistedCenterEquivKer`,
  `finrank_twistedCenter_eq_sub_rank`, `isZariskiClosed_finrank_twistedCenter_ge`,
  `finrank_twistedCenter_le_of_degeneratesTo`, `isZariskiClosed_isCommutative`,
  `DegeneratesTo.comm_of_comm`, `isZariskiClosed_isAnticommutative`,
  `DegeneratesTo.anticomm_of_anticomm`, `heisenbergStruct_anticomm_and_twistedCenter_witness`,
  `rankOneProdStruct`, `rankTwoProdStruct`, `not_degeneratesTo_rankOneProdStruct_rankTwoProdStruct`

## References

* Ivan Kaygorodov, Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*,
  arXiv:2406.07557 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section
open scoped Matrix NonUnitalAlgEquiv
namespace AlgebraVariety

/-! ### 1. Lower Triangular Borel Subgroup of `GL_n(R)` -/
section BorelSubgroups
/-- The lower-triangular Borel subgroup of `GL (Fin n) R` (`g.val i j = 0` for `i < j`). -/
def lowerBorelGL (R : Type*) [CommRing R] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | ∀ i j : Fin n, i < j → g.val i j = 0}
  one_mem' i j hij := Matrix.one_apply_ne hij.ne
  mul_mem' ha hb i j hij := Matrix.BlockTriangular.mul (b := OrderDual.toDual)
    (fun p q h ↦ ha p q h) (fun p q h ↦ hb p q h) hij
  inv_mem' {g} hg i j hij := by
    have hinv := Matrix.blockTriangular_inv_of_blockTriangular (b := OrderDual.toDual)
      (M := g.val) (fun p q h ↦ hg p q h)
    simpa only [Matrix.coe_units_inv] using @hinv i j hij

@[simp, grind =] theorem mem_lowerBorelGL_iff {R : Type*} [CommRing R] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ lowerBorelGL R n ↔ ∀ i j : Fin n, i < j → g.val i j = 0 := Iff.rfl
end BorelSubgroups

/-! ### 2. Bott–Samelson Proof of `GL_n` Borel Saturation & Grunewald–O'Halloran's Lemma -/

section BottSamelsonHelpers

private lemma fin_succ_ne {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    (⟨k.val + 1, hk⟩ : Fin n) ≠ k := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

private def parabolicRank {n : ℕ} (k : Fin n) (i : Fin n) : ℕᵒᵈ :=
  OrderDual.toDual (if i.val = k.val + 1 then k.val else i.val)

private lemma parabolicRank_lt_iff {n : ℕ} (k : Fin n) (i j : Fin n) :
    parabolicRank k j < parabolicRank k i ↔ i < j ∧ ¬ (i.val = k.val ∧ j.val = k.val + 1) := by
  change (if i.val = k.val + 1 then k.val else i.val) < (if j.val =
      k.val + 1 then k.val else j.val) ↔ _
  rw [Fin.lt_def]; split_ifs <;> omega

private def embedEquiv (n : ℕ) (k : Fin n) (hk : k.val + 1 < n) :
    Fin 2 ⊕ {i : Fin n // i ≠ k ∧ i ≠ ⟨k.val + 1, hk⟩} ≃ Fin n where
  toFun | Sum.inl 0 => k | Sum.inl 1 => ⟨k.val + 1, hk⟩ | Sum.inr u => u.val
  invFun i := if hik : i = k then Sum.inl 0
    else if hik' : i = ⟨k.val + 1, hk⟩ then Sum.inl 1 else Sum.inr ⟨i, hik, hik'⟩
  left_inv
    | Sum.inl j => by fin_cases j <;> simp [fin_succ_ne k hk]
    | Sum.inr ⟨_, hi1, hi2⟩ => by simp [hi1, hi2]
  right_inv i := by
    by_cases hik : i = k
    · simp [hik]
    · by_cases hik' : i = ⟨k.val + 1, hk⟩ <;> simp [hik, hik', fin_succ_ne k hk]

section ParabolicRing
variable {R : Type*} [CommRing R] {n : ℕ}
variable (R n) in
private def minLowerParabolic (k : Fin n) (_hk : k.val + 1 < n) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | g.val.BlockTriangular (parabolicRank k)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' hg := by
    simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular hg

private lemma mem_minLowerParabolic_iff {k : Fin n} {hk : k.val + 1 < n}
    {g : Matrix.GeneralLinearGroup (Fin n) R} : g ∈ minLowerParabolic R n k hk ↔
      ∀ i j : Fin n, i < j → ¬ (i.val = k.val ∧ j.val = k.val + 1) → g.val i j = 0 :=
  ⟨fun hg i j hij hne ↦ hg ((parabolicRank_lt_iff k i j).mpr ⟨hij, hne⟩),
    fun hg _ _ hlt ↦ have ⟨hij, hne⟩ := (parabolicRank_lt_iff k _ _).mp hlt; hg _ _ hij hne⟩

private lemma lowerBorelGL_le_minLowerParabolic (k : Fin n) (hk : k.val + 1 < n) :
    lowerBorelGL R n ≤ minLowerParabolic R n k hk :=
  fun _ hg ↦ mem_minLowerParabolic_iff.mpr fun i j hij _ ↦ hg i j hij

variable (R n) in
private def embedGL2MatHom (k : Fin n) (hk : k.val + 1 < n) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin n) (Fin n) R where
  toFun A := Matrix.reindex (embedEquiv n k hk) (embedEquiv n k hk) (Matrix.fromBlocks A 0 0 1)
  map_one' := by
    rw [Matrix.fromBlocks_one]; exact Matrix.reindexLinearEquiv_one R R (embedEquiv n k hk)
  map_mul' A B := by
    let Rest := {i : Fin n // i ≠ k ∧ i ≠ ⟨k.val + 1, hk⟩}
    have hmul : Matrix.fromBlocks (A * B) 0 0 (1 : Matrix Rest Rest R) =
        Matrix.fromBlocks A 0 0 (1 : Matrix Rest Rest R) *
          Matrix.fromBlocks B 0 0 (1 : Matrix Rest Rest R) := by simp [Matrix.fromBlocks_multiply]
    rw [hmul]; exact (Matrix.reindexLinearEquiv_mul R R
      (embedEquiv n k hk) (embedEquiv n k hk) (embedEquiv n k hk) _ _).symm

variable (R n) in
private def embedGL2 (k : Fin n) (hk : k.val + 1 < n) :
    Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin n) R :=
  Units.map (embedGL2MatHom R n k hk)

private lemma det_embedGL2 (k : Fin n) (hk : k.val + 1 < n)
    (h : Matrix.GeneralLinearGroup (Fin 2) R) : (embedGL2 R n k hk h).val.det = h.val.det := by
  change (Matrix.reindex (embedEquiv n k hk) (embedEquiv n k hk)
    (Matrix.fromBlocks h.val 0 0 1)).det = h.val.det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private lemma embedGL2_apply_eq (k : Fin n) (hk : k.val + 1 < n)
    (h : Matrix.GeneralLinearGroup (Fin 2) R) (i j : Fin n) :
    (embedGL2 R n k hk h).val i j =
      if i = k then (if j = k then h.val 0 0 else if j = ⟨k.val + 1, hk⟩ then h.val 0 1 else 0)
      else if i = ⟨k.val + 1, hk⟩ then
        (if j = k then h.val 1 0 else if j = ⟨k.val + 1, hk⟩ then h.val 1 1 else 0)
      else if i = j then 1 else 0 := by
  have hsymm (x : Fin n) : (embedEquiv n k hk).symm x =
      if hxk : x = k then Sum.inl 0
      else if hxk' : x = ⟨k.val + 1, hk⟩ then Sum.inl 1 else Sum.inr ⟨x, hxk, hxk'⟩ := rfl
  change Matrix.fromBlocks h.val 0 0 1
    ((embedEquiv n k hk).symm i) ((embedEquiv n k hk).symm j) = _
  rw [hsymm i, hsymm j]; split_ifs <;> simp_all [Subtype.ext_iff]

private lemma embedGL2_mem_minLowerParabolic (k : Fin n) (hk : k.val + 1 < n)
    (h : Matrix.GeneralLinearGroup (Fin 2) R) :
    embedGL2 R n k hk h ∈ minLowerParabolic R n k hk := by
  rw [mem_minLowerParabolic_iff]; intro i j hij hne; rw [embedGL2_apply_eq]
  have hij_ne : i ≠ j := hij.ne
  by_cases hik : i = k
  · have hjk : j ≠ k := fun hj ↦ hij_ne (hik.trans hj.symm)
    have hjk' : j ≠ ⟨k.val + 1, hk⟩ := fun hj ↦ hne ⟨hik ▸ rfl, congrArg Fin.val hj⟩
    simp only [hik, ↓reduceIte, hjk, hjk']
  · by_cases hik' : i = ⟨k.val + 1, hk⟩
    · have hjk : j ≠ k := by intro hj; rw [hik', hj, Fin.lt_def] at hij; dsimp at hij; omega
      have hjk' : j ≠ ⟨k.val + 1, hk⟩ := fun hj ↦ hij_ne (hik'.trans hj.symm)
      simp only [hik', fin_succ_ne k hk, ↓reduceIte, hjk, hjk']
    · simp only [hik, hik', hij_ne, ↓reduceIte]

private lemma embedGL2_mul_apply_pair (k : Fin n) (hk : k.val + 1 < n)
    (h : Matrix.GeneralLinearGroup (Fin 2) R) (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    (((embedGL2 R n k hk h).val * A) k j =
      h.val 0 0 * A k j + h.val 0 1 * A ⟨k.val + 1, hk⟩ j) ∧
    (((embedGL2 R n k hk h).val * A) ⟨k.val + 1, hk⟩ j =
      h.val 1 0 * A k j + h.val 1 1 * A ⟨k.val + 1, hk⟩ j) := by
  have hkk' : k ≠ ⟨k.val + 1, hk⟩ := (fin_succ_ne k hk).symm; refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k, ⟨k.val + 1, hk⟩}) (Finset.subset_univ _)
      (fun r _ hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [embedGL2_apply_eq]; simp only [↓reduceIte, hr.1, hr.2, zero_mul])]
    rw [Finset.sum_pair hkk', embedGL2_apply_eq, embedGL2_apply_eq]; simp [fin_succ_ne k hk]
  · rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k, ⟨k.val + 1, hk⟩}) (Finset.subset_univ _)
      (fun r _ hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [embedGL2_apply_eq]; simp only [fin_succ_ne k hk, ↓reduceIte, hr.1, hr.2, zero_mul])]
    rw [Finset.sum_pair hkk', embedGL2_apply_eq, embedGL2_apply_eq]; simp [fin_succ_ne k hk]

private lemma embedGL2_mul_apply_other (k : Fin n) (hk : k.val + 1 < n)
    (h : Matrix.GeneralLinearGroup (Fin 2) R) (A : Matrix (Fin n) (Fin n) R)
    {i : Fin n} (hik : i ≠ k) (hik' : i ≠ ⟨k.val + 1, hk⟩) (j : Fin n) :
    ((embedGL2 R n k hk h).val * A) i j = A i j := by
  have hrow (r : Fin n) : (embedGL2 R n k hk h).val i r * A r j =
      if i = r then A r j else 0 := by rw [embedGL2_apply_eq]; simp [hik, hik', ite_mul]
  rw [Matrix.mul_apply]; simp [hrow]

variable (R n) in
private def revPermGL : Matrix.GeneralLinearGroup (Fin n) R :=
  let W : Matrix (Fin n) (Fin n) R := (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id
  have hsq : W * W = 1 := by ext; rw [Matrix.mul_apply]; simp [W, Matrix.one_apply, Fin.rev_eq_iff]
  ⟨W, W, hsq, hsq⟩

private lemma revPermGL_sq : revPermGL R n * revPermGL R n = 1 := Units.ext (revPermGL R n).val_inv

private lemma revPermGL_conj_mem_upperTriangularGroup {b : Matrix.GeneralLinearGroup (Fin n) R}
    (hb : b ∈ lowerBorelGL R n) :
    revPermGL R n * b * revPermGL R n ∈ TauCeti.upperTriangularGroup (Fin n) R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff]; intro i j hji
  have hentry : (revPermGL R n * b * revPermGL R n).val i j = b.val i.rev j.rev := by
    simp only [Units.val_mul, revPermGL, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single j.rev
      (fun r _ hr ↦ by
        have hne : r.rev ≠ j := fun h0 ↦ hr (by rw [← h0, Fin.rev_rev]); simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Fin.rev_rev]
  rw [hentry]; exact hb i.rev j.rev (Fin.rev_lt_rev.mpr hji)
end ParabolicRing

section ParabolicField
variable {K : Type*} [Field K] {n : ℕ}
private lemma embedGL2_mem_lowerBorelGL (k : Fin n) (hk : k.val + 1 < n)
    {b : Matrix.GeneralLinearGroup (Fin 2) K} (hb : b ∈ AlgebraicGeometry.lowerBorelGL2 K) :
    embedGL2 K n k hk b ∈ lowerBorelGL K n := by
  rw [mem_lowerBorelGL_iff]; intro i j hij
  by_cases hpair : i.val = k.val ∧ j.val = k.val + 1
  · rw [Fin.ext hpair.1, show j = ⟨k.val + 1, hk⟩ from Fin.ext hpair.2, embedGL2_apply_eq]
    simpa [fin_succ_ne k hk] using AlgebraicGeometry.mem_lowerBorelGL2_iff.mp hb
  · exact mem_minLowerParabolic_iff.mp (embedGL2_mem_minLowerParabolic k hk b) i j hij hpair

private noncomputable def rowClearGL2 (u v : K) : Matrix.GeneralLinearGroup (Fin 2) K := by
  classical
  exact if hu : u = 0 then 1 else Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -v else u) else if j = 0 then 1 else 0)
    (by rw [Matrix.det_fin_two]; simp [hu])

private lemma rowClearGL2_kill (u v : K) :
    (rowClearGL2 u v).val 0 0 * u + (rowClearGL2 u v).val 0 1 * v = 0 := by
  classical dsimp only [rowClearGL2]
  split_ifs with hu <;> [simp [hu]; (change (-v) * u + u * v = 0; ring)]

private lemma minLowerParabolic_factor_right (k : Fin n) (hk : k.val + 1 < n)
    {p : Matrix.GeneralLinearGroup (Fin n) K} (hp : p ∈ minLowerParabolic K n k hk) :
    ∃ b ∈ lowerBorelGL K n, ∃ h : Matrix.GeneralLinearGroup (Fin 2) K,
      p = b * embedGL2 K n k hk h := by
  let q := p⁻¹; have hq : q ∈ minLowerParabolic K n k hk := (minLowerParabolic K n k hk).inv_mem hp
  let k' : Fin n := ⟨k.val + 1, hk⟩; let m := rowClearGL2 (q.val k k') (q.val k' k')
  let b₁ := embedGL2 K n k hk m * q
  have hb₁_para : b₁ ∈ minLowerParabolic K n k hk :=
    (minLowerParabolic K n k hk).mul_mem (embedGL2_mem_minLowerParabolic k hk m) hq
  have hb₁ : b₁ ∈ lowerBorelGL K n := by
    rw [mem_lowerBorelGL_iff]; intro i j hij
    by_cases hpair : i.val = k.val ∧ j.val = k.val + 1
    · rw [Fin.ext hpair.1, show j = k' from Fin.ext hpair.2]
      change ((embedGL2 K n k hk m).val * q.val) k k' = 0
      rw [(embedGL2_mul_apply_pair k hk m q.val k').1]; exact rowClearGL2_kill _ _
    · exact mem_minLowerParabolic_iff.mp hb₁_para i j hij hpair
  refine ⟨b₁⁻¹, (lowerBorelGL K n).inv_mem hb₁, m, ?_⟩
  have hq_eq : q = (embedGL2 K n k hk m)⁻¹ * b₁ := by simp [b₁]
  calc p = q⁻¹ := by simp [q]
    _ = b₁⁻¹ * embedGL2 K n k hk m := by rw [hq_eq, mul_inv_rev, inv_inv]

private def LeftClear : List {k : Fin n // k.val + 1 < n} →
    Matrix.GeneralLinearGroup (Fin n) K → Matrix.GeneralLinearGroup (Fin n) K → Prop
  | [], M, M' => M' = M
  | idx :: L, M, M' =>
      ∃ h : Matrix.GeneralLinearGroup (Fin 2) K, LeftClear L
          (embedGL2 K n idx.val idx.property h * M) M'

private lemma LeftClear.append {L₁ L₂ : List {k : Fin n // k.val + 1 < n}}
    {M M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) K}
    (h₁ : LeftClear L₁ M M₁) (h₂ : LeftClear L₂ M₁ M₂) : LeftClear (L₁ ++ L₂) M M₂ := by
  induction L₁ generalizing M with
  | nil => subst h₁; exact h₂
  | cons _ _ ih => rcases h₁ with ⟨h, hh⟩; exact ⟨h, ih hh⟩

private def ClearedAbove (c : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, i < j → c ≤ j.val → A i j = 0

private def PartiallyCleared (c : ℕ) (hc : c < n) (r : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ClearedAbove (c + 1) A ∧ ∀ i : Fin n, i.val < r → A i ⟨c, hc⟩ = 0

private lemma exists_inner_leftClear (c : ℕ) (hc : c < n) :
    ∀ r ≤ c, ∃ L : List {k : Fin n // k.val + 1 < n},
      ∀ A : Matrix.GeneralLinearGroup (Fin n) K, PartiallyCleared c hc 0 A.val →
        ∃ A' : Matrix.GeneralLinearGroup (Fin n) K,
          LeftClear L A A' ∧ PartiallyCleared c hc r A'.val := by
  intro r hr; induction r with
  | zero => exact ⟨[], fun A hA ↦ ⟨A, rfl, hA⟩⟩
  | succ r ih =>
      obtain ⟨L, hL⟩ := ih (by omega); have hr_lt : r < n := by omega
      have hk : (⟨r, hr_lt⟩ : Fin n).val + 1 < n := by dsimp; omega
      let k : Fin n := ⟨r, hr_lt⟩; let k' : Fin n := ⟨k.val + 1, hk⟩
      refine ⟨L ++ [⟨k, hk⟩], fun A hA ↦ ?_⟩; obtain ⟨A₁, hLA₁, hpart₁⟩ := hL A hA
      let h := rowClearGL2 (A₁.val k ⟨c, hc⟩) (A₁.val k' ⟨c, hc⟩)
      refine ⟨embedGL2 K n k hk h * A₁, hLA₁.append ⟨h, rfl⟩, ?_, ?_⟩
      · intro i j hij hcj; change ((embedGL2 K n k hk h).val * A₁.val) i j = 0
        by_cases hik : i = k
        · rw [hik, (embedGL2_mul_apply_pair k hk h A₁.val j).1, hpart₁.1 k j (hik ▸ hij) hcj,
            hpart₁.1 k' j (by rw [Fin.lt_def]; dsimp [k', k]; omega) hcj,
            mul_zero, mul_zero, add_zero]
        · by_cases hik' : i = k'
          · rw [hik', (embedGL2_mul_apply_pair k hk h A₁.val j).2,
              hpart₁.1 k j (by rw [Fin.lt_def]; dsimp [k]; omega) hcj,
              hpart₁.1 k' j (hik' ▸ hij) hcj, mul_zero, mul_zero, add_zero]
          · rw [embedGL2_mul_apply_other k hk h A₁.val hik hik' j]; exact hpart₁.1 i j hij hcj
      · intro i hi; change ((embedGL2 K n k hk h).val * A₁.val) i ⟨c, hc⟩ = 0
        by_cases hir : i.val < r
        · have hik : i ≠ k := fun h0 ↦ by rw [h0] at hir; dsimp [k] at hir; omega
          have hik' : i ≠ k' := fun h0 ↦ by rw [h0] at hir; dsimp [k', k] at hir; omega
          rw [embedGL2_mul_apply_other k hk h A₁.val hik hik' ⟨c, hc⟩]; exact hpart₁.2 i hir
        · rw [show i = k from Fin.ext (by dsimp [k]; omega),
            (embedGL2_mul_apply_pair k hk h A₁.val ⟨c, hc⟩).1]; exact rowClearGL2_kill _ _

private lemma exists_outer_leftClear :
    ∀ c ≤ n, ∃ L : List {k : Fin n // k.val + 1 < n},
      ∀ A : Matrix.GeneralLinearGroup (Fin n) K, ClearedAbove c A.val →
        ∃ A' : Matrix.GeneralLinearGroup (Fin n) K,
          LeftClear L A A' ∧ ClearedAbove 0 A'.val := by
  intro c hc_le; induction c with
  | zero => exact ⟨[], fun A hA ↦ ⟨A, rfl, hA⟩⟩
  | succ c ih =>
      have hc : c < n := by omega
      obtain ⟨L_step, hstep⟩ := exists_inner_leftClear (K := K) c hc c le_rfl
      obtain ⟨L_rest, hrest⟩ := ih (by omega); refine ⟨L_step ++ L_rest, fun A hA ↦ ?_⟩
      obtain ⟨A₁, hL₁, hpart₁⟩ := hstep A ⟨hA, fun _ hi ↦ by omega⟩
      have hclear₁ : ClearedAbove c A₁.val := fun i j hij hcj ↦ by
        by_cases hcj' : c + 1 ≤ j.val
        · exact hpart₁.1 i j hij hcj'
        · rw [show j = ⟨c, hc⟩ from Fin.ext (by dsimp; omega)] at hij ⊢
          exact hpart₁.2 i (Fin.lt_def.mp hij)
      obtain ⟨A', hL₂, hclear'⟩ := hrest A₁ hclear₁; exact ⟨A', hL₁.append hL₂, hclear'⟩

private lemma exists_list_leftClear_lowerBorelGL :
    ∃ L : List {k : Fin n // k.val + 1 < n},
      ∀ M : Matrix.GeneralLinearGroup (Fin n) K, ∃ b ∈ lowerBorelGL K n, LeftClear L M b := by
  obtain ⟨L, hL⟩ := exists_outer_leftClear (K := K) (n := n) n le_rfl; refine ⟨L, fun M ↦ ?_⟩
  obtain ⟨b, hLb, hb⟩ := hL M (fun _ j _ hnj ↦ absurd j.isLt (not_lt.mpr hnj))
  exact ⟨b, fun i j hij ↦ hb i j hij (Nat.zero_le _), hLb⟩
end ParabolicField

section ParabolicSaturation
variable {K : Type*} [Field K] {n : ℕ} {σ : Type*}
  [MulAction (Matrix.GeneralLinearGroup (Fin n) K) (σ → K)]
private def parabolicSat (k : Fin n) (hk : k.val + 1 < n) (Z : Set (σ → K)) : Set (σ → K) :=
  {x : σ → K | ∃ p ∈ minLowerParabolic K n k hk, p • x ∈ Z}

private lemma lowerBorelStable_parabolicSat (k : Fin n) (hk : k.val + 1 < n) (Z : Set (σ → K)) :
    ∀ b ∈ lowerBorelGL K n, ∀ x ∈ parabolicSat k hk Z, b • x ∈ parabolicSat k hk Z := by
  rintro b hb x ⟨p, hp, hpx⟩
  exact ⟨p * b⁻¹, (minLowerParabolic K n k hk).mul_mem hp
    ((minLowerParabolic K n k hk).inv_mem (lowerBorelGL_le_minLowerParabolic k hk hb)),
    by rwa [mul_smul, inv_smul_smul]⟩

private lemma parabolicSat_eq_exists_embedGL2 (k : Fin n) (hk : k.val + 1 < n) {Z : Set (σ → K)}
    (hB : ∀ b ∈ lowerBorelGL K n, ∀ x ∈ Z, b • x ∈ Z) : parabolicSat k hk Z =
      {x : σ → K | ∃ h : Matrix.GeneralLinearGroup (Fin 2) K, embedGL2 K n k hk h • x ∈ Z} := by
  ext x; refine ⟨?_, fun ⟨h, hh⟩ ↦ ⟨embedGL2 K n k hk h, embedGL2_mem_minLowerParabolic k hk h, hh⟩⟩
  rintro ⟨p, hp, hpx⟩; obtain ⟨b, hb, h, rfl⟩ := minLowerParabolic_factor_right k hk hp
  have hbx := hB b⁻¹ ((lowerBorelGL K n).inv_mem hb) _ hpx
  exact ⟨h, by rwa [← mul_smul, inv_mul_cancel_left] at hbx⟩

private lemma isClosed_parabolicSat [IsAlgClosed K]
    (P : σ → MvPolynomial ((Fin n × Fin n) ⊕ σ) K) (N : σ → ℕ)
    (hact : ∀ (g : Matrix.GeneralLinearGroup (Fin n) K) (x : σ → K) (s : σ),
      (g • x) s = MvPolynomial.aeval (Sum.elim (fun p : Fin n × Fin n ↦ g.val p.1 p.2) x) (P s) /
        (g.val.det) ^ (N s))
    (k : Fin n) (hk : k.val + 1 < n) {Z : Set (σ → K)}
    (hZ : @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) Z)
    (hB : ∀ b ∈ lowerBorelGL K n, ∀ x ∈ Z, b • x ∈ Z) :
    @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (parabolicSat k hk Z) := by
  rw [parabolicSat_eq_exists_embedGL2 k hk hB]
  let act2 : MulAction (Matrix.GeneralLinearGroup (Fin 2) K) (σ → K) :=
    MulAction.compHom (σ → K) (embedGL2 K n k hk)
  let entryPoly (p : Fin n × Fin n) : MvPolynomial ((Fin 2 × Fin 2) ⊕ σ) K :=
    if p.1 = k then if p.2 = k then MvPolynomial.X (Sum.inl (0, 0))
      else if p.2 = ⟨k.val + 1, hk⟩ then MvPolynomial.X (Sum.inl (0, 1)) else 0
    else if p.1 = ⟨k.val + 1, hk⟩ then if p.2 = k then MvPolynomial.X (Sum.inl (1, 0))
      else if p.2 = ⟨k.val + 1, hk⟩ then MvPolynomial.X (Sum.inl (1, 1)) else 0
    else if p.1 = p.2 then 1 else 0
  let P₂ : σ → MvPolynomial ((Fin 2 × Fin 2) ⊕ σ) K := fun s ↦
    MvPolynomial.aeval (Sum.elim entryPoly (fun t ↦ MvPolynomial.X (Sum.inr t))) (P s)
  have hact₂ (h : Matrix.GeneralLinearGroup (Fin 2) K) (x : σ → K) (s : σ) :
      (@SMul.smul _ _ act2.toSMul h x) s =
        MvPolynomial.aeval (Sum.elim (fun q : Fin 2 × Fin 2 ↦ h.val q.1 q.2) x) (P₂ s) /
          (h.val.det) ^ (N s) := by
    change (embedGL2 K n k hk h • x) s = _; rw [hact (embedGL2 K n k hk h) x s, det_embedGL2]
    congr 1; simp only [P₂, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun φ ↦ MvPolynomial.aeval φ (P s)) (funext fun u ↦ ?_)
    rcases u with ⟨i, j⟩ | t
    · simp only [Sum.elim_inl, entryPoly, embedGL2_apply_eq]; split_ifs <;> simp
    · simp
  exact @AlgebraicGeometry.isClosed_affineZariski_gl2Action_of_lowerBorelStable K σ _ _ act2 P₂ N
    hact₂ Z hZ (fun b hb x hx ↦ hB (embedGL2 K n k hk b) (embedGL2_mem_lowerBorelGL k hk hb) x hx)
end ParabolicSaturation
end BottSamelsonHelpers

section GLSaturation
variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {σ : Type*}
  [MulAction (Matrix.GeneralLinearGroup (Fin n) K) (σ → K)]
/-- **Bott–Samelson `GL_n` Borel saturation theorem (lower-triangular Borel).** -/
theorem isClosed_affineZariski_glAction_of_lowerBorelStable
    (P : σ → MvPolynomial ((Fin n × Fin n) ⊕ σ) K) (N : σ → ℕ)
    (hact : ∀ (g : Matrix.GeneralLinearGroup (Fin n) K) (x : σ → K) (s : σ),
      (g • x) s = MvPolynomial.aeval (Sum.elim (fun p : Fin n × Fin n ↦ g.val p.1 p.2) x) (P s) /
        (g.val.det) ^ (N s))
    {Z : Set (σ → K)} (hZ : @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) Z)
    (hB : ∀ b ∈ lowerBorelGL K n, ∀ x ∈ Z, b • x ∈ Z) :
    @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
      {x : σ → K | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • x ∈ Z} := by
  let foldSat (L : List {k : Fin n // k.val + 1 < n}) : Set (σ → K) :=
    L.foldr (fun idx S ↦ parabolicSat idx.val idx.property S) Z
  have hfold_cs (L : List {k : Fin n // k.val + 1 < n}) :
      @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (foldSat L) ∧
        (∀ b ∈ lowerBorelGL K n, ∀ x ∈ foldSat L, b • x ∈ foldSat L) := by
    induction L with
    | nil => exact ⟨hZ, hB⟩
    | cons idx L ih => exact ⟨isClosed_parabolicSat P N hact idx.val idx.property ih.1 ih.2,
        lowerBorelStable_parabolicSat idx.val idx.property (foldSat L)⟩
  have hfold_sub (L : List {k : Fin n // k.val + 1 < n}) :
      foldSat L ⊆ {x : σ → K | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • x ∈ Z} := by
    induction L with
    | nil => exact fun x hx ↦ ⟨1, by simpa [foldSat] using hx⟩
    | cons idx L ih =>
        rintro x ⟨p, _, hpx⟩; obtain ⟨g, hg⟩ := ih hpx; exact ⟨g * p, by rwa [mul_smul]⟩
  have hmem_fold : ∀ (L : List {k : Fin n // k.val + 1 < n})
      (g b : Matrix.GeneralLinearGroup (Fin n) K) (x : σ → K),
      b ∈ lowerBorelGL K n → LeftClear L g⁻¹ b → g • x ∈ Z → x ∈ foldSat L := by
    intro L; induction L with
    | nil => intro g b x hb hL hgx; dsimp [LeftClear] at hL
             simpa [foldSat] using hB g⁻¹ (hL ▸ hb) (g • x) hgx
    | cons idx L ih =>
        intro g b x hb ⟨h, hh⟩ hgx; let g₁ := g * embedGL2 K n idx.val idx.property h⁻¹
        have hg₁inv : g₁⁻¹ = embedGL2 K n idx.val idx.property h * g⁻¹ := by
            simp [g₁, mul_inv_rev, map_inv]
        have hg₁x : g₁ • (embedGL2 K n idx.val idx.property h • x) ∈ Z := by
          simpa [g₁, mul_smul, ← map_mul] using hgx
        exact ⟨embedGL2 K n idx.val idx.property h, embedGL2_mem_minLowerParabolic idx.val
            idx.property h,
          ih g₁ b (embedGL2 K n idx.val idx.property h • x) hb (hg₁inv.symm ▸ hh) hg₁x⟩
  obtain ⟨L, hL⟩ := exists_list_leftClear_lowerBorelGL (K := K) (n := n)
  have heq : {x : σ → K | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • x ∈ Z} = foldSat L :=
    Set.Subset.antisymm (fun x ⟨g, hgx⟩ ↦ by
      obtain ⟨b, hb, hclear⟩ := hL g⁻¹; exact hmem_fold L g b x hb hclear hgx) (hfold_sub L)
  rw [heq]; exact (hfold_cs L).1

/-- **Bott–Samelson `GL_n` Borel saturation theorem (upper-triangular Borel).** -/
theorem isClosed_affineZariski_glAction_of_upperBorelStable
    (P : σ → MvPolynomial ((Fin n × Fin n) ⊕ σ) K) (N : σ → ℕ)
    (hact : ∀ (g : Matrix.GeneralLinearGroup (Fin n) K) (x : σ → K) (s : σ),
      (g • x) s = MvPolynomial.aeval (Sum.elim (fun p : Fin n × Fin n ↦ g.val p.1 p.2) x) (P s) /
        (g.val.det) ^ (N s))
    {Z : Set (σ → K)} (hZ : @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) Z)
    (hB : ∀ b ∈ TauCeti.upperTriangularGroup (Fin n) K, ∀ x ∈ Z, b • x ∈ Z) :
    @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
      {x : σ → K | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • x ∈ Z} := by
  let w := revPermGL K n; let Z' : Set (σ → K) := (fun y ↦ w • y) ⁻¹' Z
  have hZ' : @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) Z' := by
    let Q : σ → MvPolynomial σ K := fun s ↦ MvPolynomial.aeval
      (Sum.elim (fun p : Fin n × Fin n ↦ MvPolynomial.C (w.val p.1 p.2)) MvPolynomial.X) (P s) *
      MvPolynomial.C ((w.val.det ^ (N s))⁻¹)
    have hcont : @Continuous (σ → K) (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
        (AlgebraicGeometry.affineZariskiTopology K σ) (fun y ↦ w • y) := by
      have hfun : (fun y : σ → K ↦ w • y) = (fun y s ↦ MvPolynomial.aeval y (Q s)) := by
        funext y s
        rw [hact w y s, map_mul, MvPolynomial.aeval_C, MvPolynomial.comp_aeval_apply,
          div_eq_mul_inv]
        exact congrArg (· * _) (congrArg (fun φ ↦ MvPolynomial.aeval φ (P s))
          (funext fun u ↦ by rcases u with p | t <;> simp))
      rw [hfun]; exact AlgebraicGeometry.continuous_affineZariski_poly Q
    exact @IsClosed.preimage _ _ (AlgebraicGeometry.affineZariskiTopology K σ)
      (AlgebraicGeometry.affineZariskiTopology K σ) _ hcont _ hZ
  have hB' : ∀ b ∈ lowerBorelGL K n, ∀ x ∈ Z', b • x ∈ Z' := fun b hb x hx ↦ by
    change w • (b • x) ∈ Z
    have hsmul : w • (b • x) = (w * b * w) • (w • x) :=
      (mul_smul w b x).symm.trans (by
        conv_lhs => rw [← mul_one (w * b), ← revPermGL_sq (R := K) (n := n)]
        simp [mul_smul, mul_assoc, w])
    rw [hsmul]; exact hB _ (revPermGL_conj_mem_upperTriangularGroup hb) _ hx
  have heq : {x : σ → K | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • x ∈ Z} =
      {x : σ → K | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, g • x ∈ Z'} := by
    ext x; refine ⟨fun ⟨g, hg⟩ ↦ ⟨w * g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨w * g, by rwa [mul_smul]⟩⟩
    change w • ((w * g) • x) ∈ Z; rwa [← mul_smul, ← mul_assoc, revPermGL_sq, one_mul]
  rw [heq]; exact isClosed_affineZariski_glAction_of_lowerBorelStable P N hact hZ' hB'
end GLSaturation

section AlgStructBorel
private lemma isZariskiClosed_iff_isClosed_affineZariski {K : Type*} [Field K] {n : ℕ}
    {S : Set (AlgStruct K n)} : IsZariskiClosed S ↔ @IsClosed (AlgStruct K n)
      (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n × Fin n)) S :=
  isZariskiClosed_iff_exists_ideal.trans AlgebraicGeometry.isClosed_affineZariski_iff.symm

private noncomputable def conjActionPoly (K : Type*) [Field K] (n : ℕ)
    (s : Fin n × Fin n × Fin n) :
    MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)) K :=
  let M : Matrix (Fin n) (Fin n) _ := Matrix.of fun p q ↦ MvPolynomial.X (Sum.inl (p, q))
  ∑ a, ∑ b, ∑ r,
    M s.2.2 r * M.adjugate a s.1 * M.adjugate b s.2.1 * MvPolynomial.X (Sum.inr (a, b, r))

private lemma conjAction_eq_aeval_div_det_sq {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (c : AlgStruct K n) (s : Fin n × Fin n × Fin n) :
    conjAction g c s = MvPolynomial.aeval
      (Sum.elim (fun p : Fin n × Fin n ↦ g.val p.1 p.2) c) (conjActionPoly K n s) /
        (g.val.det) ^ 2 := by
  rcases s with ⟨i, j, k⟩
  let ev := MvPolynomial.aeval (R := K) (Sum.elim (fun p : Fin n × Fin n ↦ g.val p.1 p.2) c)
  let M : Matrix (Fin n) (Fin n) (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)) K) :=
    Matrix.of fun p q ↦ MvPolynomial.X (Sum.inl (p, q))
  have hM : ev.mapMatrix M = g.val := by ext p q; simp [M, ev, AlgHom.mapMatrix_apply]
  have hAdj : ev.mapMatrix M.adjugate = g.val.adjugate := by rw [AlgHom.map_adjugate, hM]
  have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  have hinv_adj : g.val.adjugate = g.val.det • (g⁻¹).val := by
    calc g.val.adjugate = ((g⁻¹).val * g.val) * g.val.adjugate := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = g.val.det • (g⁻¹).val := by
          rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hinv_entry (p q : Fin n) : (g⁻¹).val p q = g.val.adjugate p q / g.val.det := by
    have hpq := congrFun (congrFun hinv_adj p) q
    simp only [Matrix.smul_apply, smul_eq_mul] at hpq; rw [hpq, mul_div_cancel_left₀ _ hdet]
  change conjAction g c (i, j, k) = ev (conjActionPoly K n (i, j, k)) / g.val.det ^ 2
  rw [conjAction_apply, conjActionPoly, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hadj_a : ev (M.adjugate a i) = g.val.adjugate a i := congrFun (congrFun hAdj a) i
  have hadj_b : ev (M.adjugate b j) = g.val.adjugate b j := congrFun (congrFun hAdj b) j
  simp only [map_mul]; rw [show ev (M k r) = g.val k r by simp [M, ev], hadj_a, hadj_b,
    show ev (MvPolynomial.X (Sum.inr (a, b, r))) = c (a, b, r) by simp [ev],
    hinv_entry a i, hinv_entry b j]; field_simp [hdet]

private lemma exists_isomorphic_mem_of_closed_saturation {K : Type*} [Field K] {n : ℕ}
    {R : Set (AlgStruct K n)} (hS : IsZariskiClosed
      {c : AlgStruct K n | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, conjAction g c ∈ R})
    {c₁ c₂ : AlgStruct K n} (hc₁ : ∃ d₁ ∈ R, Isomorphic c₁ d₁) (hdeg : DegeneratesTo c₁ c₂) :
    ∃ d₂ ∈ R, Isomorphic c₂ d₂ := by
  rcases hc₁ with ⟨_, hd₁, g₁, rfl⟩
  obtain ⟨g₂, hg₂⟩ := hdeg.mem_of_isZariskiClosed hS
    (fun h c ⟨g, hg⟩ ↦ ⟨g * h⁻¹, by rwa [conjAction_mul, conjAction_inv_conjAction]⟩)
    (show ∃ g, conjAction g c₁ ∈ R from ⟨g₁, hd₁⟩)
  exact ⟨conjAction g₂ c₂, hg₂, g₂, rfl⟩

section AlgClosedBorel
variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
/-- Over `[IsAlgClosed K]`, the `GL_n(K)`-saturation of a `lowerBorelGL`-stable closed set is
Zariski-closed. -/
theorem isZariskiClosed_glSaturation_of_lowerBorelStable {R : Set (AlgStruct K n)}
    (hR : IsZariskiClosed R) (hB : ∀ b ∈ lowerBorelGL K n, ∀ c ∈ R, conjAction b c ∈ R) :
    IsZariskiClosed
      {c : AlgStruct K n | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, conjAction g c ∈ R} := by
  let act : MulAction (Matrix.GeneralLinearGroup (Fin n) K) (AlgStruct K n) :=
    { smul := conjAction, one_smul := conjAction_one, mul_smul := conjAction_mul }
  rw [isZariskiClosed_iff_isClosed_affineZariski] at hR ⊢
  exact @isClosed_affineZariski_glAction_of_lowerBorelStable K _ _ n (Fin n × Fin n × Fin n) act
    (conjActionPoly K n) (fun _ ↦ 2) conjAction_eq_aeval_div_det_sq R hR hB

/-- Over `[IsAlgClosed K]`, the `GL_n(K)`-saturation of a `TauCeti.upperTriangularGroup`-stable
closed set is Zariski-closed. -/
theorem isZariskiClosed_glSaturation_of_upperBorelStable {R : Set (AlgStruct K n)}
    (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ TauCeti.upperTriangularGroup (Fin n) K, ∀ c ∈ R, conjAction b c ∈ R) :
    IsZariskiClosed
      {c : AlgStruct K n | ∃ g : Matrix.GeneralLinearGroup (Fin n) K, conjAction g c ∈ R} := by
  let act : MulAction (Matrix.GeneralLinearGroup (Fin n) K) (AlgStruct K n) :=
    { smul := conjAction, one_smul := conjAction_one, mul_smul := conjAction_mul }
  rw [isZariskiClosed_iff_isClosed_affineZariski] at hR ⊢
  exact @isClosed_affineZariski_glAction_of_upperBorelStable K _ _ n (Fin n × Fin n × Fin n) act
    (conjActionPoly K n) (fun _ ↦ 2) conjAction_eq_aeval_div_det_sq R hR hB

/-- **Grunewald–O'Halloran Borel non-degeneration lemma (lower-triangular Borel).** -/
theorem exists_isomorphic_mem_of_degeneratesTo_of_lowerBorelStable {R : Set (AlgStruct K n)}
    (hR : IsZariskiClosed R) (hB : ∀ b ∈ lowerBorelGL K n, ∀ c ∈ R, conjAction b c ∈ R)
    {c₁ c₂ : AlgStruct K n} (hc₁ : ∃ d₁ ∈ R, Isomorphic c₁ d₁) (hdeg : DegeneratesTo c₁ c₂) :
    ∃ d₂ ∈ R, Isomorphic c₂ d₂ := exists_isomorphic_mem_of_closed_saturation
  (isZariskiClosed_glSaturation_of_lowerBorelStable hR hB) hc₁ hdeg

/-- **Grunewald–O'Halloran Borel non-degeneration criterion (contrapositive, lower Borel).** -/
theorem not_degeneratesTo_of_lowerBorelStable {R : Set (AlgStruct K n)}
    (hR : IsZariskiClosed R) (hB : ∀ b ∈ lowerBorelGL K n, ∀ c ∈ R, conjAction b c ∈ R)
    {c₁ c₂ : AlgStruct K n} (hc₁ : ∃ g : Matrix.GeneralLinearGroup (Fin n) K, conjAction g c₁ ∈ R)
    (hc₂ : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, conjAction g c₂ ∉ R) :
    ¬ DegeneratesTo c₁ c₂ := fun hdeg ↦ by
  rcases hc₁ with ⟨g₁, hg₁⟩; obtain ⟨_, hd₂, g₂, rfl⟩ :=
    exists_isomorphic_mem_of_degeneratesTo_of_lowerBorelStable hR hB ⟨_, hg₁, g₁, rfl⟩ hdeg
  exact hc₂ g₂ hd₂

/-- **Grunewald–O'Halloran Borel non-degeneration lemma (upper-triangular Borel).** -/
theorem exists_isomorphic_mem_of_degeneratesTo_of_upperBorelStable {R : Set (AlgStruct K n)}
    (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ TauCeti.upperTriangularGroup (Fin n) K, ∀ c ∈ R, conjAction b c ∈ R)
    {c₁ c₂ : AlgStruct K n} (hc₁ : ∃ d₁ ∈ R, Isomorphic c₁ d₁) (hdeg : DegeneratesTo c₁ c₂) :
    ∃ d₂ ∈ R, Isomorphic c₂ d₂ := exists_isomorphic_mem_of_closed_saturation
  (isZariskiClosed_glSaturation_of_upperBorelStable hR hB) hc₁ hdeg

/-- Contrapositive Borel non-degeneration criterion for `TauCeti.upperTriangularGroup (Fin n) K`. -/
theorem not_degeneratesTo_of_upperBorelStable {R : Set (AlgStruct K n)}
    (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ TauCeti.upperTriangularGroup (Fin n) K, ∀ c ∈ R, conjAction b c ∈ R)
    {c₁ c₂ : AlgStruct K n} (hc₁ : ∃ g : Matrix.GeneralLinearGroup (Fin n) K, conjAction g c₁ ∈ R)
    (hc₂ : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, conjAction g c₂ ∉ R) :
    ¬ DegeneratesTo c₁ c₂ := fun hdeg ↦ by
  rcases hc₁ with ⟨g₁, hg₁⟩; obtain ⟨_, hd₂, g₂, rfl⟩ :=
    exists_isomorphic_mem_of_degeneratesTo_of_upperBorelStable hR hB ⟨_, hg₁, g₁, rfl⟩ hdeg
  exact hc₂ g₂ hd₂

/-- **Grunewald–O'Halloran Borel non-degeneration lemma** for any Borel subgroup of `GL_n`. -/
theorem exists_isomorphic_mem_of_degeneratesTo_of_isBorelOverAlgClosed
    {I : TauCeti.HopfIdeal K (TauCeti.GeneralLinear.coordinateHopfAlgebra K n)}
    (hI : TauCeti.HopfIdeal.IsBorelOverAlgClosed K
      (TauCeti.FiniteTypeCommHopfAlgCat.of K (TauCeti.GeneralLinear.coordinateHopfAlgebra K n)) I)
    {R : Set (AlgStruct K n)} (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ TauCeti.GeneralLinear.hopfIdealPointsSubgroup n I K, ∀ c ∈ R, conjAction b c ∈ R)
    {c₁ c₂ : AlgStruct K n} (hc₁ : ∃ d₁ ∈ R, Isomorphic c₁ d₁) (hdeg : DegeneratesTo c₁ c₂) :
    ∃ d₂ ∈ R, Isomorphic c₂ d₂ := by
  obtain ⟨p, rfl⟩ :=
    (TauCeti.GeneralLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate I).mp hI
  let g₀ : Matrix.GeneralLinearGroup (Fin n) K := TauCeti.GeneralLinear.pointsMulEquiv n p
  have hR' : IsZariskiClosed (conjAction g₀⁻¹ '' R) :=
    (isZariskiClosed_image_conjAction_iff g₀⁻¹).mpr hR
  have hB' : ∀ u ∈ TauCeti.upperTriangularGroup (Fin n) K, ∀ c' ∈ conjAction g₀⁻¹ '' R,
      conjAction u c' ∈ conjAction g₀⁻¹ '' R := by
    rintro u hu _ ⟨c, hc, rfl⟩
    let D := TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K n
    let q := (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) n).symm u
    have hq_def : q ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K n) D (CommAlgCat.of K K) := by
      rw [TauCeti.GeneralLinear.UpperTriangular.mem_definingPointsSubgroup_iff,
        MulEquiv.apply_symm_apply]; exact hu
    have hq_of := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff
      (_root_.CommHopfAlgCat.of K (TauCeti.GeneralLinear.coordinateHopfAlgebra K n))
      D (CommAlgCat.of K K) q).mpr
      ((TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hq_def)
    have hpq_of : p * q * p⁻¹ ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of K (TauCeti.GeneralLinear.coordinateHopfAlgebra K n))
        (D.conjugate p) (CommAlgCat.of K K) := by
      simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
        (TauCeti.CommHopfAlgCat.pointConjugation_mem_conjugate_iff D p (CommAlgCat.of K K) q).mpr
          hq_of
    have hpq := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K n) (D.conjugate p) (CommAlgCat.of K K)
      (p * q * p⁻¹)).mpr
      ((TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hpq_of)
    have hconj_mem : g₀ * u * g₀⁻¹ ∈
        TauCeti.GeneralLinear.hopfIdealPointsSubgroup n (D.conjugate p) K := by
      simpa only [map_mul, map_inv, g₀, q, MulEquiv.apply_symm_apply] using
        (TauCeti.GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff n
          (D.conjugate p) K (p * q * p⁻¹)).mpr hpq
    exact ⟨conjAction (g₀ * u * g₀⁻¹) c, hB _ hconj_mem c hc,
      by simp only [conjAction_mul, conjAction_inv_conjAction]⟩
  rcases hc₁ with ⟨d₁, hd₁, h₁⟩
  obtain ⟨_, ⟨d₂, hd₂, rfl⟩, h₂⟩ := exists_isomorphic_mem_of_degeneratesTo_of_upperBorelStable
    hR' hB' ⟨conjAction g₀⁻¹ d₁, ⟨d₁, hd₁, rfl⟩, h₁.trans ⟨g₀⁻¹, rfl⟩⟩ hdeg
  exact ⟨d₂, hd₂, h₂.trans ⟨g₀, conjAction_conjAction_inv g₀ d₂⟩⟩
end AlgClosedBorel
end AlgStructBorel

/-! ### 3. Twisted Center `Z_ξ(A)` and Symmetry/Antisymmetry Semicontinuity -/

section TwistedCenterGeneral
/-- The `ξ`-twisted center `Z_ξ(A) = {x : A | ∀ y : A, x * y = ξ • (y * x)}` of `A`. -/
def twistedCenter (R : Type*) [CommRing R] (ξ : R) (A : Type*)
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    Submodule R A where
  carrier := {x : A | ∀ y : A, x * y = ξ • (y * x)}
  zero_mem' _ := by simp
  add_mem' hx₁ hx₂ y := by rw [add_mul, mul_add, smul_add, hx₁ y, hx₂ y]
  smul_mem' r {x} hx y := by
    rw [smul_mul_assoc, hx y, smul_smul, mul_comm r ξ, ← smul_smul, ← mul_smul_comm]

@[simp, grind =] theorem mem_twistedCenter_iff {R : Type*} [CommRing R] {ξ : R} {A : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {x : A} :
    x ∈ twistedCenter R ξ A ↔ ∀ y : A, x * y = ξ • (y * x) := Iff.rfl
section Transfer
variable {R : Type*} [CommRing R] (ξ : R) {A B : Type*}
  [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
/-- A non-unital `R`-algebra equivalence induces an `R`-linear equivalence on `twistedCenter`. -/
def twistedCenterLinearEquivOfAlgEquiv (e : A ≃ₙₐ[R] B) :
    twistedCenter R ξ A ≃ₗ[R] twistedCenter R ξ B where
  toFun x := ⟨e x.val, fun y ↦ by
    rw [← e.apply_symm_apply y, ← map_mul, x.property
        (e.symm y), map_smul, map_mul, e.apply_symm_apply]⟩
  invFun y := ⟨e.symm y.val, fun x ↦ by
    rw [← e.symm_apply_apply x, ← map_mul, y.property (e x), map_smul, map_mul, e.symm_apply_apply]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x₁ x₂ := Subtype.ext (map_add e x₁.val x₂.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)

@[simp, grind =] theorem coe_twistedCenterLinearEquivOfAlgEquiv_apply (e : A ≃ₙₐ[R] B)
    (x : twistedCenter R ξ A) : (twistedCenterLinearEquivOfAlgEquiv ξ e x : B) = e x.val := rfl

@[simp, grind =] theorem coe_twistedCenterLinearEquivOfAlgEquiv_symm_apply (e : A ≃ₙₐ[R] B)
    (y : twistedCenter R ξ B) :
    ((twistedCenterLinearEquivOfAlgEquiv ξ e).symm y : A) = e.symm y.val := rfl
end Transfer
/-- Isomorphic structure constant tensors have equal `ξ`-twisted center `finrank`. -/
theorem finrank_twistedCenter_eq_of_isomorphic {R : Type*} [CommRing R] (ξ : R) {n : ℕ}
    {c₁ c₂ : AlgStruct R n} (h : Isomorphic c₁ c₂) :
    Module.finrank R (twistedCenter R ξ c₁.Alg) = Module.finrank R (twistedCenter R ξ c₂.Alg) := by
  rcases isomorphic_iff_nonempty_algEquiv.mp h with ⟨e⟩
  exact (twistedCenterLinearEquivOfAlgEquiv ξ e).finrank_eq
end TwistedCenterGeneral

section TwistedCenterLinearSystem
variable {R : Type*} [CommRing R] {n : ℕ}
/-- The `n² × n` coefficient matrix for `twistedCenter R ξ` (`(j,k), i ↦ c(i,j,k) - ξ c(j,i,k)`). -/
def twistedCenterSystemMatrix (c : AlgStruct R n) (ξ : R) : Matrix (Fin n × Fin n) (Fin n) R :=
  Matrix.of fun jk i ↦ c (i, jk.1, jk.2) - ξ * c (jk.1, i, jk.2)

theorem twistedCenterSystemMatrix_def (c : AlgStruct R n) (ξ : R) : twistedCenterSystemMatrix c ξ =
    Matrix.of fun jk i ↦ c (i, jk.1, jk.2) - ξ * c (jk.1, i, jk.2) := rfl

@[simp, grind =] theorem twistedCenterSystemMatrix_apply (c : AlgStruct R n) (ξ : R)
    (j k i : Fin n) : twistedCenterSystemMatrix c ξ (j, k) i = c (i, j, k) - ξ * c (j, i, k) := rfl

/-- Canonical `R`-linear equivalence identifying `twistedCenter R ξ c.Alg` with `ker M_ξ(c)`. -/
def twistedCenterEquivKer (c : AlgStruct R n) (ξ : R) :
    twistedCenter R ξ c.Alg ≃ₗ[R] LinearMap.ker (twistedCenterSystemMatrix c ξ).mulVecLin := by
  have hcoord (x y : c.Alg) (k : Fin n) : (x * y - ξ • (y * x)).val k =
      ∑ j, y.val j * ((twistedCenterSystemMatrix c ξ *ᵥ x.val) (j, k)) := by
    simp only [LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val, LinearMap.BilinAlg.smul_val,
      AlgStruct.toBilinMap_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, twistedCenterSystemMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmem (x : c.Alg) : x ∈ twistedCenter R ξ c.Alg ↔
      x.val ∈ LinearMap.ker (twistedCenterSystemMatrix c ξ).mulVecLin := by
    rw [mem_twistedCenter_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hx ↦ funext fun ⟨j, k⟩ ↦ ?_, fun hker y ↦ sub_eq_zero.mp ?_⟩
    · have h0 := hcoord x (c.basisElem j) k; rw [hx (c.basisElem j), sub_self] at h0
      simpa [AlgStruct.basisElem_val, Pi.single_apply, ite_mul] using h0.symm
    · ext k; rw [hcoord x y k, hker]; simp
  exact { toFun := fun x ↦ ⟨x.val.val, (hmem x.val).mp x.property⟩
          invFun := fun v ↦ ⟨LinearMap.toBilinAlg c.toBilinMap v.val,
            (hmem (LinearMap.toBilinAlg c.toBilinMap v.val)).mpr v.property⟩
          left_inv := fun _ ↦ Subtype.ext (LinearMap.BilinAlg.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }

@[simp, grind =] theorem coe_twistedCenterEquivKer_apply (c : AlgStruct R n) (ξ : R)
    (x : twistedCenter R ξ c.Alg) : (twistedCenterEquivKer c ξ x : Fin n → R) = x.val.val := rfl

@[simp, grind =] theorem coe_twistedCenterEquivKer_symm_apply (c : AlgStruct R n) (ξ : R)
    (v : LinearMap.ker (twistedCenterSystemMatrix c ξ).mulVecLin) :
    ((twistedCenterEquivKer c ξ).symm v : c.Alg) = LinearMap.toBilinAlg c.toBilinMap v.val := rfl
end TwistedCenterLinearSystem

section TwistedCenterField
variable {K : Type*} [Field K] {n : ℕ}
/-- Over a field `K`, `finrank K (twistedCenter K ξ c.Alg)` equals `n - rank (M_ξ(c))`. -/
theorem finrank_twistedCenter_eq_sub_rank (c : AlgStruct K n) (ξ : K) :
    Module.finrank K (twistedCenter K ξ c.Alg) = n - (twistedCenterSystemMatrix c ξ).rank := by
  rw [(twistedCenterEquivKer c ξ).finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (twistedCenterSystemMatrix c ξ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at h
  omega

/-- Over a field `K`, the `ξ`-twisted center of an `n`-dimensional algebra has dimension `≤ n`. -/
theorem finrank_twistedCenter_le (c : AlgStruct K n) (ξ : K) :
    Module.finrank K (twistedCenter K ξ c.Alg) ≤ n := by
  rw [finrank_twistedCenter_eq_sub_rank]; exact Nat.sub_le _ _

variable (K n) in
/-- Over a field `K`, the `ξ`-twisted center of `(0 : AlgStruct K n).Alg` has dimension `n`. -/
@[simp] theorem finrank_twistedCenter_zero (ξ : K) :
    Module.finrank K (twistedCenter K ξ (0 : AlgStruct K n).Alg) = n := by
  have h0 : twistedCenterSystemMatrix (0 : AlgStruct K n) ξ = 0 := by
    ext ⟨j, k⟩ i; simp [twistedCenterSystemMatrix_apply]
  rw [finrank_twistedCenter_eq_sub_rank, h0, Matrix.rank_zero, Nat.sub_zero]

variable (K n) in
private noncomputable def univTwistedCenterMatrix (ξ : K) :
    Matrix (Fin n × Fin n) (Fin n) (MvPolynomial (Fin n × Fin n × Fin n) K) :=
  Matrix.of fun jk i ↦
    MvPolynomial.X (i, jk.1, jk.2) - MvPolynomial.C ξ * MvPolynomial.X (jk.1, i, jk.2)

private lemma univTwistedCenterMatrix_map_aeval (c : AlgStruct K n) (ξ : K) :
    (univTwistedCenterMatrix K n ξ).map (MvPolynomial.aeval c) = twistedCenterSystemMatrix c ξ := by
  ext ⟨j, k⟩ i; simp [univTwistedCenterMatrix, twistedCenterSystemMatrix_apply]

/-- Over any field `K`, `{c | d ≤ finrank K (twistedCenter K ξ c.Alg)}` is Zariski-closed. -/
theorem isZariskiClosed_finrank_twistedCenter_ge (ξ : K) (d : ℕ) :
    IsZariskiClosed {c : AlgStruct K n | d ≤ Module.finrank K (twistedCenter K ξ c.Alg)} := by
  by_cases hd : n < d
  · have hempty : {c : AlgStruct K n | d ≤ Module.finrank K (twistedCenter K ξ c.Alg)} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (finrank_twistedCenter_le c ξ) hd
    rw [hempty]; exact isZariskiClosed_empty
  · push Not at hd; let p : ℕ := n - d
    let minors : Set (MvPolynomial (Fin n × Fin n × Fin n) K) :=
      {q | ∃ (r : Fin (p + 1) ↪ Fin n × Fin n) (col : Fin (p + 1) ↪ Fin n),
        q = ((univTwistedCenterMatrix K n ξ).submatrix r col).det}
    refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span minors, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext c
    simp only [Set.mem_ofPred_eq, finrank_twistedCenter_eq_sub_rank]
    have hrank_le : (twistedCenterSystemMatrix c ξ).rank ≤ n := by
      simpa [Fintype.card_fin] using (twistedCenterSystemMatrix c ξ).rank_le_card_width
    have hiff : d ≤ n - (twistedCenterSystemMatrix c ξ).rank ↔
        (twistedCenterSystemMatrix c ξ).rank ≤ p := by omega
    rw [hiff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    have hdet (r : Fin (p + 1) ↪ Fin n × Fin n) (col : Fin (p + 1) ↪ Fin n) :
        MvPolynomial.aeval c ((univTwistedCenterMatrix K n ξ).submatrix r col).det =
          ((twistedCenterSystemMatrix c ξ).submatrix r col).det := by
      rw [AlgHom.map_det (MvPolynomial.aeval c), AlgHom.mapMatrix_apply,
        ← Matrix.submatrix_map, univTwistedCenterMatrix_map_aeval]
    exact ⟨fun h r col ↦ (hdet r col).symm.trans (h _ ⟨r, col, rfl⟩),
      fun h _ ⟨r, col, hq⟩ ↦ hq ▸ (hdet r col).trans (h r col)⟩

/-- **Upper semicontinuity of twisted-center dimension** along degenerations. -/
theorem finrank_twistedCenter_le_of_degeneratesTo (ξ : K) {c₁ c₂ : AlgStruct K n}
    (hdeg : DegeneratesTo c₁ c₂) :
    Module.finrank K (twistedCenter K ξ c₁.Alg) ≤ Module.finrank K (twistedCenter K ξ c₂.Alg) := by
  let d := Module.finrank K (twistedCenter K ξ c₁.Alg)
  exact DegeneratesTo.mem_of_isZariskiClosed (isZariskiClosed_finrank_twistedCenter_ge ξ d)
    (fun g c hc ↦ le_trans hc (finrank_twistedCenter_eq_of_isomorphic ξ ⟨g, rfl⟩).le)
    (show d ≤ Module.finrank K (twistedCenter K ξ c₁.Alg) from le_rfl) hdeg

private lemma forall_mul_eq_smul_swap_iff_finrank_ge (c : AlgStruct K n) (ξ : K) :
    (∀ x y : c.Alg, x * y = ξ • (y * x)) ↔ n ≤ Module.finrank K (twistedCenter K ξ c.Alg) := by
  let _ : Module.Finite K c.Alg := Module.Finite.of_basis c.basis
  have hdim : Module.finrank K c.Alg = n := by
    rw [Module.finrank_eq_card_basis c.basis, Fintype.card_fin]
  have htop : (∀ x y : c.Alg, x * y = ξ • (y * x)) ↔ twistedCenter K ξ c.Alg = ⊤ :=
    ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ h x,
      fun h x y ↦ mem_twistedCenter_iff.mp (h ▸ Submodule.mem_top) y⟩
  rw [htop]; exact ⟨fun h ↦ by rw [h, finrank_top, hdim], fun h ↦ Submodule.eq_top_of_finrank_eq
    ((le_antisymm (finrank_twistedCenter_le c ξ) h).trans hdim.symm)⟩

/-- Over any field `K`, the commutative locus `{c | ∀ x y : c.Alg, x * y = y * x}` is closed. -/
theorem isZariskiClosed_isCommutative :
    IsZariskiClosed {c : AlgStruct K n | ∀ x y : c.Alg, x * y = y * x} := by
  have heq : {c : AlgStruct K n | ∀ x y : c.Alg, x * y = y * x} =
      {c : AlgStruct K n | n ≤ Module.finrank K (twistedCenter K 1 c.Alg)} := by
    ext c; simpa only [Set.mem_ofPred_eq, one_smul] using forall_mul_eq_smul_swap_iff_finrank_ge c 1
  rw [heq]; exact isZariskiClosed_finrank_twistedCenter_ge 1 n

/-- Commutativity is preserved under degenerations over any field `K`. -/
theorem DegeneratesTo.comm_of_comm {c₁ c₂ : AlgStruct K n} (hdeg : DegeneratesTo c₁ c₂)
    (hcomm : ∀ x y : c₁.Alg, x * y = y * x) : ∀ x y : c₂.Alg, x * y = y * x := by
  have h₁ := (forall_mul_eq_smul_swap_iff_finrank_ge c₁ 1).mp (by simpa [one_smul] using hcomm)
  simpa [one_smul] using (forall_mul_eq_smul_swap_iff_finrank_ge c₂ 1).mpr
    (h₁.trans (finrank_twistedCenter_le_of_degeneratesTo 1 hdeg))

/-- Over any field `K`, `{c | ∀ x y : c.Alg, x * y = -(y * x)}` is Zariski-closed. -/
theorem isZariskiClosed_isAnticommutative :
    IsZariskiClosed {c : AlgStruct K n | ∀ x y : c.Alg, x * y = -(y * x)} := by
  have heq : {c : AlgStruct K n | ∀ x y : c.Alg, x * y = -(y * x)} =
      {c : AlgStruct K n | n ≤ Module.finrank K (twistedCenter K (-1) c.Alg)} := by
    ext c; simpa only [Set.mem_ofPred_eq, neg_one_smul] using
      forall_mul_eq_smul_swap_iff_finrank_ge c (-1)
  rw [heq]; exact isZariskiClosed_finrank_twistedCenter_ge (-1) n

/-- Anticommutativity (`x * y = -(y * x)`) is preserved under degenerations over any field `K`. -/
theorem DegeneratesTo.anticomm_of_anticomm {c₁ c₂ : AlgStruct K n} (hdeg : DegeneratesTo c₁ c₂)
    (hanti : ∀ x y : c₁.Alg, x * y = -(y * x)) : ∀ x y : c₂.Alg, x * y = -(y * x) := by
  have h₁ := (forall_mul_eq_smul_swap_iff_finrank_ge c₁ (-1)).mp
    (by simpa [neg_one_smul] using hanti)
  simpa [neg_one_smul] using (forall_mul_eq_smul_swap_iff_finrank_ge c₂ (-1)).mpr
    (h₁.trans (finrank_twistedCenter_le_of_degeneratesTo (-1) hdeg))
end TwistedCenterField

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- Concrete twisted-center witness on `heisenbergStruct K` over `[Field K] [CharZero K]`. -/
theorem heisenbergStruct_anticomm_and_twistedCenter_witness (K : Type*) [Field K] [CharZero K] :
    (∀ x y : (heisenbergStruct K).Alg, x * y = -(y * x)) ∧
      Module.finrank K (twistedCenter K (-1) (heisenbergStruct K).Alg) = 3 ∧
      ¬ (∀ x y : (heisenbergStruct K).Alg, x * y = y * x) ∧
      Module.finrank K (twistedCenter K 1 (heisenbergStruct K).Alg) <
        Module.finrank K (twistedCenter K 1 (0 : AlgStruct K 3).Alg) := by
  have hvar := heisenbergStruct_mem_varieties K; rw [varietyOfIdentities_union] at hvar
  have hanti (x y : (heisenbergStruct K).Alg) : x * y = -(y * x) := eq_neg_of_add_eq_zero_left
    (mul_add_mul_swap_eq_zero_of_anticomm (hvar.1 (anticommIdentity K) (by simp)) x y)
  have hdim_neg : Module.finrank K (twistedCenter K (-1) (heisenbergStruct K).Alg) = 3 :=
    le_antisymm (finrank_twistedCenter_le (heisenbergStruct K) (-1))
      ((forall_mul_eq_smul_swap_iff_finrank_ge (heisenbergStruct K) (-1)).mp
        (by simpa [neg_one_smul] using hanti))
  have hw_pos (u : FreeMagma (Fin 2)) : 1 ≤ magmaWeight u := by
    induction u using FreeMagma.recOnMul with | ih1 _ => simp | ih2 _ _ _ _ => simp; omega
  have hnot_comm : ¬ (∀ x y : (heisenbergStruct K).Alg, x * y = y * x) := fun hcomm ↦ by
    apply (heisenbergStruct_not_mem_nilpotent_one K).1
    rw [mem_varietyOfIdentities_iff, satisfiesIdentities_nilpotentIdentities_iff]
    intro w hw v; induction w using FreeMagma.recOnMul with
    | ih1 _ => simp [magmaWeight_of] at hw
    | ih2 w₁ w₂ _ _ =>
        rw [magmaWeight_mul] at hw
        have hw1 : magmaWeight w₁ = 1 := by have := hw_pos w₁; have := hw_pos w₂; omega
        have hw2 : magmaWeight w₂ = 1 := by omega
        induction w₁ using FreeMagma.recOnMul with
        | ih2 u₁ u₂ _ _ => have := hw_pos u₁; have := hw_pos u₂; simp at hw1; omega
        | ih1 a =>
            induction w₂ using FreeMagma.recOnMul with
            | ih2 u₁ u₂ _ _ => have := hw_pos u₁; have := hw_pos u₂; simp at hw2; omega
            | ih1 b =>
                change v a * v b = 0
                have hsum : (2 : K) • (v a * v b) = 0 := (two_smul K (v a * v b)).trans (by
                  conv_lhs => rhs; rw [hanti (v a) (v b), hcomm (v b) (v a)]
                  exact add_neg_cancel _)
                exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  refine ⟨hanti, hdim_neg, hnot_comm, ?_⟩; rw [finrank_twistedCenter_zero]
  refine lt_of_le_of_ne (finrank_twistedCenter_le (heisenbergStruct K) 1) fun heq ↦ hnot_comm ?_
  simpa [one_smul] using (forall_mul_eq_smul_swap_iff_finrank_ge _ 1).mpr heq.ge

/-- Structure constant tensor on `R³` with single nonzero product `e₀ * e₁ = e₂`. -/
def rankOneProdStruct (R : Type*) [CommRing R] : AlgStruct R 3 :=
  fun p ↦ if p = (0, 1, 2) then 1 else 0

theorem rankOneProdStruct_def (R : Type*) [CommRing R] :
    rankOneProdStruct R = fun p ↦ if p = (0, 1, 2) then 1 else 0 := rfl

@[simp, grind =] theorem rankOneProdStruct_apply (R : Type*) [CommRing R]
    (p : Fin 3 × Fin 3 × Fin 3) : rankOneProdStruct R p = if p = (0, 1, 2) then 1 else 0 := rfl

/-- Structure constant tensor on `R³` with `e₀ * e₁ = e₁` and `e₀ * e₂ = e₂` (derived rank 2). -/
def rankTwoProdStruct (R : Type*) [CommRing R] : AlgStruct R 3 :=
  fun p ↦ if p = (0, 1, 1) ∨ p = (0, 2, 2) then 1 else 0

theorem rankTwoProdStruct_def (R : Type*) [CommRing R] :
    rankTwoProdStruct R = fun p ↦ if p = (0, 1, 1) ∨ p = (0, 2, 2) then 1 else 0 := rfl

@[simp, grind =] theorem rankTwoProdStruct_apply (R : Type*) [CommRing R]
    (p : Fin 3 × Fin 3 × Fin 3) :
    rankTwoProdStruct R p = if p = (0, 1, 1) ∨ p = (0, 2, 2) then 1 else 0 := rfl

/-- Concrete witness for `not_degeneratesTo_of_lowerBorelStable` over `[IsAlgClosed K]`. -/
theorem not_degeneratesTo_rankOneProdStruct_rankTwoProdStruct
    (K : Type*) [Field K] [IsAlgClosed K] :
    ¬ DegeneratesTo (rankOneProdStruct K) (rankTwoProdStruct K) := by
  let R : Set (AlgStruct K 3) := {c | ∀ i j : Fin 3, c (i, j, 0) = 0 ∧ c (i, j, 1) = 0}
  have hR : IsZariskiClosed R := by
    let eqs : Set (MvPolynomial (Fin 3 × Fin 3 × Fin 3) K) :=
      {q | ∃ (i j : Fin 3) (k : Fin 2), q = MvPolynomial.X (i, j, ⟨k.val, by omega⟩)}
    refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span eqs, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext c; simp only [Set.mem_ofPred_eq, R]
    refine ⟨fun hc i j ↦ ⟨by simpa using hc _ ⟨i, j, 0, rfl⟩,
      by simpa using hc _ ⟨i, j, 1, rfl⟩⟩, fun hc _ ⟨i, j, k, hq⟩ ↦ ?_⟩
    subst hq; fin_cases k <;> [simpa using (hc i j).1; simpa using (hc i j).2]
  have hB : ∀ b ∈ lowerBorelGL K 3, ∀ c ∈ R, conjAction b c ∈ R := fun b hb c hc i j ↦ by
    have hb02 : b.val 0 2 = 0 := hb 0 2 (by decide); have hb12 : b.val 1 2 = 0 := hb 1 2 (by decide)
    refine ⟨?_, ?_⟩ <;> rw [conjAction_apply] <;>
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_ <;>
      [rw [Fin.sum_univ_three, (hc a d).1, (hc a d).2, hb02];
       rw [Fin.sum_univ_three, (hc a d).1, (hc a d).2, hb12]] <;> simp
  have hc₁ : ∃ g : Matrix.GeneralLinearGroup (Fin 3) K, conjAction g (rankOneProdStruct K) ∈ R :=
    ⟨1, by rw [conjAction_one]; intro i j; simp [rankOneProdStruct_apply]⟩
  have hc₂ : ∀ g : Matrix.GeneralLinearGroup (Fin 3) K, conjAction g (rankTwoProdStruct K) ∉ R := by
    intro g hg; let d := conjAction g (rankTwoProdStruct K)
    have hd_span (x y : Fin 3 → K) :
        d.toBilinMap x y = (d.toBilinMap x y 2) • Pi.single (M := fun _ ↦ K) (2 : Fin 3) 1 := by
      ext k; have hk01 : ∀ i j, d (i, j, 0) = 0 ∧ d (i, j, 1) = 0 := hg
      fin_cases k <;> [simp [AlgStruct.toBilinMap_apply, (hk01 _ _).1];
        simp [AlgStruct.toBilinMap_apply, (hk01 _ _).2]; simp]
    let e0 : Fin 3 → K := Pi.single 0 1
    let e1 : Fin 3 → K := Pi.single 1 1; let e2 : Fin 3 → K := Pi.single 2 1
    have hw1 : (rankTwoProdStruct K).toBilinMap e0 e1 = e1 := by
      ext k; rw [AlgStruct.toBilinMap_single_single]; fin_cases k <;> simp [e1]
    have hw2 : (rankTwoProdStruct K).toBilinMap e0 e2 = e2 := by
      ext k; rw [AlgStruct.toBilinMap_single_single]; fin_cases k <;> simp [e2]
    let u1 : Fin 3 → K := g.val.mulVec e1; let u2 : Fin 3 → K := g.val.mulVec e2
    have hu1 : u1 = d.toBilinMap (g.val.mulVec e0) u1 := by
      simp [d, conjAction_toBilinMap, Matrix.mulVec_mulVec, hw1, u1]
    have hu2 : u2 = d.toBilinMap (g.val.mulVec e0) u2 := by
      simp [d, conjAction_toBilinMap, Matrix.mulVec_mulVec, hw2, u2]
    have hrel : (u2 2) • u1 = (u1 2) • u2 := by
      conv_lhs => rw [hu1, hd_span]
      conv_rhs => rw [hu2, hd_span]
      rw [← hu1, ← hu2, smul_smul, smul_smul, mul_comm]
    have hrel' : (u2 2) • e1 = (u1 2) • e2 := by
      simpa [u1, u2, Matrix.mulVec_smul, Matrix.mulVec_mulVec] using congrArg (g⁻¹).val.mulVec hrel
    have hu1_2 : u1 2 = 0 := by simpa [e1, e2, Pi.single_apply] using (congrFun hrel' 2).symm
    have he1_zero : e1 = 0 := by
      have hu1_zero : u1 = 0 := by rw [hu1, hd_span, ← hu1, hu1_2, zero_smul]
      simpa [u1, Matrix.mulVec_mulVec] using congrArg (g⁻¹).val.mulVec hu1_zero
    exact one_ne_zero (by simpa [e1, Pi.single_apply] using congrFun he1_zero 1 : (1 : K) = 0)
  exact not_degeneratesTo_of_lowerBorelStable hR hB hc₁ hc₂
end Witnesses
end AlgebraVariety
