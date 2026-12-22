module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Logic.Equiv.Fin.Basic

import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Blockwise Discrete Fourier Transforms on Product Grids

Blockwise (fiberwise) discrete Fourier analysis for complex-vector-valued signals of length
$N = L M$ (`Fin (L * M) → E`, `[NeZero L]`), partitioning a length-$(LM)$ vector into $L$ vector
blocks of length $M$ via Mathlib's canonical product-grid equivalence
`finProdFinEquiv : Fin L × Fin M ≃ Fin (L * M)` and applying an $L$-point cyclic transform across
blocks in each intra-block coordinate:

1. **Vector-block slicing and joining**: `ZMod.blockSlice` and `ZMod.blockJoin` assembling and
   disassembling $L$ vector blocks in `ZMod L → Fin M → E` along `finProdFinEquiv`.
2. **Blockwise DFT, normalized IDFT, and unnormalized IDFT**: `ZMod.blockDFT`,
   `ZMod.blockIDFT`, and `ZMod.blockUnnormalizedIDFT`, with explicit `Finset.range L`
   complex-exponential sum representations and exact inversion theorems (`ZMod.blockDFT_blockIDFT`,
   `ZMod.blockIDFT_blockDFT`, `ZMod.inv_smul_blockDFT_blockUnnormalizedIDFT`).
3. **Blockwise Parseval--Plancherel identities**: `ZMod.sum_norm_blockDFT_sq_eq` and
   `ZMod.sum_norm_blockUnnormalizedIDFT_sq_eq` on any complex inner product space $E$.
4. **Single-block ($L = 1$), radix-2 ($L = 2$) butterfly specializations, and $N = 6$ witness**:
   `ZMod.blockDFT_one_eq_self`, `ZMod.blockIDFT_one_eq_self`,
   `ZMod.blockUnnormalizedIDFT_one_eq_self`, `ZMod.blockUnnormalizedIDFT_two_zero`,
   `ZMod.blockUnnormalizedIDFT_two_one`, `ZMod.blockIDFT_two_zero`, `ZMod.blockIDFT_two_one`, and
   `ZMod.blockUnnormalizedIDFT_six_witness`.

## Main declarations

* `ZMod.blockSlice`, `ZMod.blockSlice_def`, `ZMod.blockSlice_apply`,
  `ZMod.blockJoin`, `ZMod.blockJoin_def`, `ZMod.blockJoin_apply`,
  `ZMod.blockJoin_blockSlice`, `ZMod.blockSlice_blockJoin`
* `ZMod.blockDFT`, `ZMod.blockIDFT`, `ZMod.blockUnnormalizedIDFT`,
  `ZMod.blockDFT_blockIDFT`, `ZMod.blockIDFT_blockDFT`,
  `ZMod.blockDFT_blockUnnormalizedIDFT`, `ZMod.inv_smul_blockDFT_blockUnnormalizedIDFT`
* `ZMod.blockUnnormalizedIDFT_eq_sum_range`, `ZMod.blockIDFT_eq_sum_range`,
  `ZMod.blockDFT_eq_sum_range`
* `ZMod.sum_norm_blockDFT_sq_eq`, `ZMod.sum_norm_blockUnnormalizedIDFT_sq_eq`
* `ZMod.blockDFT_one_eq_self`, `ZMod.blockIDFT_one_eq_self`,
  `ZMod.blockUnnormalizedIDFT_one_eq_self`, `ZMod.blockUnnormalizedIDFT_two_zero`,
  `ZMod.blockUnnormalizedIDFT_two_one`, `ZMod.blockIDFT_two_zero`, `ZMod.blockIDFT_two_one`,
  `ZMod.blockUnnormalizedIDFT_six_witness`

## References

* Saulo Queiroz, João P. Vilela, Edmundo Monteiro, *Is FFT Fast Enough for Beyond-5G
  Communications?*, arXiv:2012.07497 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace ZMod

namespace ZMod

section BlockSlicing

section

variable {L M : ℕ} [NeZero L] {E : Type*}

/-- Extracts the $l$-th vector block ($l \in \mathbb{Z}/L\mathbb{Z}$) of length $M$ from a flat
signal $X \colon \mathrm{Fin}(L M) \to E$, given by $m \mapsto X_{\mathrm{val}(l) M + m}$ via
`finProdFinEquiv`. -/
def blockSlice (X : Fin (L * M) → E) (l : ZMod L) (m : Fin M) : E :=
  X (finProdFinEquiv (⟨l.val, l.val_lt⟩, m))

/-- Definitional equality for `ZMod.blockSlice`. -/
theorem blockSlice_def (X : Fin (L * M) → E) :
    blockSlice X = fun l m ↦ X (finProdFinEquiv (⟨l.val, l.val_lt⟩, m)) := by rfl

/-- Pointwise evaluation formula for `ZMod.blockSlice`. -/
@[simp, grind =]
theorem blockSlice_apply (X : Fin (L * M) → E) (l : ZMod L) (m : Fin M) :
    blockSlice X l m = X (finProdFinEquiv (⟨l.val, l.val_lt⟩, m)) := by rfl

@[simp]
theorem blockSlice_zero [Zero E] : blockSlice (0 : Fin (L * M) → E) = 0 := by rfl

@[simp]
theorem blockSlice_add [Add E] (X Y : Fin (L * M) → E) :
    blockSlice (X + Y) = blockSlice X + blockSlice Y := by rfl

@[simp]
theorem blockSlice_smul [SMul ℂ E] (c : ℂ) (X : Fin (L * M) → E) :
    blockSlice (c • X) = c • blockSlice X := by rfl

end

section

variable {L M : ℕ} {E : Type*}

/-- Assembles a family of $L$ vector blocks $\mathbf{x} \colon \mathbb{Z}/L\mathbb{Z} \to
(\mathrm{Fin}\, M \to E)$ into a flat signal on $\mathrm{Fin}(L M)$ via `finProdFinEquiv.symm`. -/
def blockJoin (x : ZMod L → Fin M → E) (k : Fin (L * M)) : E :=
  x ((finProdFinEquiv.symm k).1.val : ZMod L) (finProdFinEquiv.symm k).2

/-- Definitional equality for `ZMod.blockJoin`. -/
theorem blockJoin_def (x : ZMod L → Fin M → E) :
    blockJoin x = fun k ↦
      x ((finProdFinEquiv.symm k).1.val : ZMod L) (finProdFinEquiv.symm k).2 := by rfl

/-- Pointwise evaluation formula for `ZMod.blockJoin`. -/
@[simp, grind =]
theorem blockJoin_apply (x : ZMod L → Fin M → E) (k : Fin (L * M)) :
    blockJoin x k =
      x ((finProdFinEquiv.symm k).1.val : ZMod L) (finProdFinEquiv.symm k).2 := by rfl

@[simp]
theorem blockJoin_zero [Zero E] : blockJoin (0 : ZMod L → Fin M → E) = 0 := by rfl

@[simp]
theorem blockJoin_add [Add E] (x y : ZMod L → Fin M → E) :
    blockJoin (x + y) = blockJoin x + blockJoin y := by rfl

@[simp]
theorem blockJoin_smul [SMul ℂ E] (c : ℂ) (x : ZMod L → Fin M → E) :
    blockJoin (c • x) = c • blockJoin x := by rfl

end

section

variable {L M : ℕ} [NeZero L] {E : Type*}

@[simp]
theorem blockJoin_blockSlice (X : Fin (L * M) → E) :
    blockJoin (blockSlice X) = X := by
  ext k
  rw [blockJoin_apply, blockSlice_apply]
  congr 1
  have hlt : (finProdFinEquiv.symm k).1.val < L :=
    (finProdFinEquiv.symm k).1.isLt
  have hfin : (⟨((finProdFinEquiv.symm k).1.val : ZMod L).val,
      ((finProdFinEquiv.symm k).1.val : ZMod L).val_lt⟩ : Fin L) =
      (finProdFinEquiv.symm k).1 := by
    ext
    exact val_natCast_of_lt hlt
  rw [hfin, Prod.mk.eta, Equiv.apply_symm_apply]

@[simp]
theorem blockSlice_blockJoin (x : ZMod L → Fin M → E) :
    blockSlice (blockJoin x) = x := by
  ext l m
  rw [blockSlice_apply, blockJoin_apply, Equiv.symm_apply_apply, natCast_zmod_val]

@[simp]
theorem blockSlice_eq_iff (X Y : Fin (L * M) → E) :
    blockSlice X = blockSlice Y ↔ X = Y := by
  constructor
  · intro h
    rw [← blockJoin_blockSlice X, ← blockJoin_blockSlice Y, h]
  · intro h
    rw [h]

end

end BlockSlicing

section BlockTransform

variable {L M : ℕ} [NeZero L] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Blockwise discrete Fourier transform on $\mathrm{Fin}(L M) \to E$, applying the
$L$-point cyclic DFT `ZMod.dft` across the $L$ blocks in each coordinate $m \in \mathrm{Fin}\,M$. -/
noncomputable def blockDFT (X : Fin (L * M) → E) : Fin (L * M) → E :=
  blockJoin fun q m ↦ 𝓕 (fun l : ZMod L ↦ blockSlice X l m) q

/-- Definitional equality for `ZMod.blockDFT`. -/
theorem blockDFT_def (X : Fin (L * M) → E) :
    blockDFT X = blockJoin fun q m ↦ 𝓕 (fun l : ZMod L ↦ blockSlice X l m) q := by rfl

/-- Normalized blockwise inverse discrete Fourier transform on $\mathrm{Fin}(L M) \to E$,
applying `ZMod.dft.symm` (with $L^{-1}$ normalization) across the $L$ blocks in each coordinate
$m \in \mathrm{Fin}\,M$. -/
noncomputable def blockIDFT (Y : Fin (L * M) → E) : Fin (L * M) → E :=
  blockJoin fun l m ↦ 𝓕⁻ (fun q : ZMod L ↦ blockSlice Y q m) l

/-- Definitional equality for `ZMod.blockIDFT`. -/
theorem blockIDFT_def (Y : Fin (L * M) → E) :
    blockIDFT Y = blockJoin fun l m ↦ 𝓕⁻ (fun q : ZMod L ↦ blockSlice Y q m) l := by rfl

/-- Unnormalized blockwise inverse discrete Fourier transform on $\mathrm{Fin}(L M) \to E$,
computing $\sum_{l \in \mathbb{Z}/L\mathbb{Z}} e^{2\pi i q l / L} \mathbf{x}_l(m)$ in each
coordinate $m \in \mathrm{Fin}\,M$. -/
noncomputable def blockUnnormalizedIDFT (X : Fin (L * M) → E) : Fin (L * M) → E :=
  blockJoin fun q m ↦ ∑ l : ZMod L, stdAddChar (q * l) • blockSlice X l m

/-- Definitional equality for `ZMod.blockUnnormalizedIDFT`. -/
theorem blockUnnormalizedIDFT_def (X : Fin (L * M) → E) :
    blockUnnormalizedIDFT X =
      blockJoin fun q m ↦ ∑ l : ZMod L, stdAddChar (q * l) • blockSlice X l m := by rfl

theorem blockSlice_blockDFT (X : Fin (L * M) → E) (q : ZMod L) (m : Fin M) :
    blockSlice (blockDFT X) q m = 𝓕 (fun l : ZMod L ↦ blockSlice X l m) q := by
  rw [blockDFT_def, blockSlice_blockJoin]

theorem blockSlice_blockIDFT (Y : Fin (L * M) → E) (l : ZMod L) (m : Fin M) :
    blockSlice (blockIDFT Y) l m = 𝓕⁻ (fun q : ZMod L ↦ blockSlice Y q m) l := by
  rw [blockIDFT_def, blockSlice_blockJoin]

theorem blockSlice_blockUnnormalizedIDFT (X : Fin (L * M) → E) (q : ZMod L) (m : Fin M) :
    blockSlice (blockUnnormalizedIDFT X) q m =
      ∑ l : ZMod L, stdAddChar (q * l) • blockSlice X l m := by
  rw [blockUnnormalizedIDFT_def, blockSlice_blockJoin]

@[simp]
theorem blockDFT_zero : blockDFT (0 : Fin (L * M) → E) = 0 := by
  rw [← blockSlice_eq_iff]
  ext q m
  have h0 : (fun l : ZMod L ↦ blockSlice (0 : Fin (L * M) → E) l m) = 0 := rfl
  rw [blockSlice_blockDFT, h0, map_zero]
  rfl

@[simp]
theorem blockDFT_add (X Y : Fin (L * M) → E) :
    blockDFT (X + Y) = blockDFT X + blockDFT Y := by
  rw [← blockSlice_eq_iff]
  ext q m
  simp only [blockSlice_blockDFT, blockSlice_add, Pi.add_apply]
  exact congrFun
    (dft.map_add (fun l ↦ blockSlice X l m) (fun l ↦ blockSlice Y l m)) q

@[simp]
theorem blockDFT_smul (c : ℂ) (X : Fin (L * M) → E) :
    blockDFT (c • X) = c • blockDFT X := by
  rw [← blockSlice_eq_iff]
  ext q m
  simp only [blockSlice_blockDFT, blockSlice_smul, Pi.smul_apply]
  exact congrFun (dft.map_smul c (fun l ↦ blockSlice X l m)) q

@[simp]
theorem blockIDFT_zero : blockIDFT (0 : Fin (L * M) → E) = 0 := by
  rw [← blockSlice_eq_iff]
  ext l m
  have h0 : (fun q : ZMod L ↦ blockSlice (0 : Fin (L * M) → E) q m) = 0 := rfl
  rw [blockSlice_blockIDFT, h0, map_zero]
  rfl

@[simp]
theorem blockIDFT_add (X Y : Fin (L * M) → E) :
    blockIDFT (X + Y) = blockIDFT X + blockIDFT Y := by
  rw [← blockSlice_eq_iff]
  ext l m
  simp only [blockSlice_blockIDFT, blockSlice_add, Pi.add_apply]
  exact congrFun
    (dft.symm.map_add (fun q ↦ blockSlice X q m) (fun q ↦ blockSlice Y q m)) l

@[simp]
theorem blockIDFT_smul (c : ℂ) (X : Fin (L * M) → E) :
    blockIDFT (c • X) = c • blockIDFT X := by
  rw [← blockSlice_eq_iff]
  ext l m
  simp only [blockSlice_blockIDFT, blockSlice_smul, Pi.smul_apply]
  exact congrFun (dft.symm.map_smul c (fun q ↦ blockSlice X q m)) l

@[simp]
theorem blockUnnormalizedIDFT_zero : blockUnnormalizedIDFT (0 : Fin (L * M) → E) = 0 := by
  rw [← blockSlice_eq_iff]
  ext q m
  simp only [blockSlice_blockUnnormalizedIDFT, blockSlice_zero, Pi.zero_apply, smul_zero,
    Finset.sum_const_zero]

@[simp]
theorem blockUnnormalizedIDFT_add (X Y : Fin (L * M) → E) :
    blockUnnormalizedIDFT (X + Y) = blockUnnormalizedIDFT X + blockUnnormalizedIDFT Y := by
  rw [← blockSlice_eq_iff]
  ext q m
  simp only [blockSlice_blockUnnormalizedIDFT, blockSlice_add, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]

@[simp]
theorem blockUnnormalizedIDFT_smul (c : ℂ) (X : Fin (L * M) → E) :
    blockUnnormalizedIDFT (c • X) = c • blockUnnormalizedIDFT X := by
  rw [← blockSlice_eq_iff]
  ext q m
  simp only [blockSlice_blockUnnormalizedIDFT, blockSlice_smul, Pi.smul_apply, Finset.smul_sum,
    smul_comm c]

/-- Relates the unnormalized and normalized blockwise inverse DFTs by scaling by $L$. -/
theorem blockUnnormalizedIDFT_eq_smul_blockIDFT (X : Fin (L * M) → E) :
    blockUnnormalizedIDFT X = (L : ℂ) • blockIDFT X := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [← blockSlice_eq_iff]
  ext q m
  rw [blockSlice_smul, Pi.smul_apply, Pi.smul_apply, blockSlice_blockIDFT,
    blockSlice_blockUnnormalizedIDFT, invDFT_apply, smul_smul, mul_inv_cancel₀ hL, one_smul]
  simp_rw [mul_comm q]

/-- Left inversion: `ZMod.blockDFT` followed by `ZMod.blockIDFT` recovers the original signal. -/
@[simp]
theorem blockIDFT_blockDFT (X : Fin (L * M) → E) :
    blockIDFT (blockDFT X) = X := by
  rw [← blockSlice_eq_iff]
  ext l m
  rw [blockSlice_blockIDFT]
  have hfn : (fun q : ZMod L ↦ blockSlice (blockDFT X) q m) =
      𝓕 (fun l' : ZMod L ↦ blockSlice X l' m) := by
    ext q
    exact blockSlice_blockDFT X q m
  rw [hfn, dft.symm_apply_apply]

/-- Right inversion: `ZMod.blockIDFT` followed by `ZMod.blockDFT` recovers the original signal. -/
@[simp]
theorem blockDFT_blockIDFT (Y : Fin (L * M) → E) :
    blockDFT (blockIDFT Y) = Y := by
  rw [← blockSlice_eq_iff]
  ext q m
  rw [blockSlice_blockDFT]
  have hfn : (fun l : ZMod L ↦ blockSlice (blockIDFT Y) l m) =
      𝓕⁻ (fun q' : ZMod L ↦ blockSlice Y q' m) := by
    ext l
    exact blockSlice_blockIDFT Y l m
  rw [hfn, dft.apply_symm_apply]

/-- Composing `ZMod.blockUnnormalizedIDFT` with `ZMod.blockDFT` scales the signal by $L$. -/
theorem blockDFT_blockUnnormalizedIDFT (X : Fin (L * M) → E) :
    blockDFT (blockUnnormalizedIDFT X) = (L : ℂ) • X := by
  rw [blockUnnormalizedIDFT_eq_smul_blockIDFT, blockDFT_smul, blockDFT_blockIDFT]

/-- Exact inversion of the unnormalized blockwise IDFT via $L^{-1} \cdot \mathcal{F}_{L,M}$. -/
theorem inv_smul_blockDFT_blockUnnormalizedIDFT (X : Fin (L * M) → E) :
    (L : ℂ)⁻¹ • blockDFT (blockUnnormalizedIDFT X) = X := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [blockDFT_blockUnnormalizedIDFT, smul_smul, inv_mul_cancel₀ hL, one_smul]

private lemma sum_zmod_eq_fin {N : ℕ} [NeZero N] {A : Type*} [AddCommMonoid A]
    (g : ZMod N → A) : ∑ x : ZMod N, g x = ∑ i : Fin N, g (i.val : ZMod N) := by
  have h1 : ∑ x : ZMod N, g x = ∑ x : ZMod N, g (x.val : ZMod N) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [natCast_zmod_val]
  rw [h1, sum_val_eq_sum_range (fun i ↦ g (i : ZMod N)), ← Fin.sum_univ_eq_sum_range]

private lemma stdAddChar_natCast_mul_exp_pos (a b : ℕ) :
    stdAddChar ((a : ZMod L) * (b : ZMod L)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (L : ℂ))) := by
  rw [show ((a : ZMod L) * (b : ZMod L)) = (((a * b : ℕ) : ℤ) : ZMod L) by push_cast; rfl,
    stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_natCast_mul_exp_neg (a b : ℕ) :
    stdAddChar (-((a : ZMod L) * (b : ZMod L))) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (L : ℂ))) := by
  rw [show -((a : ZMod L) * (b : ZMod L)) = (((-((a * b : ℕ) : ℤ)) : ℤ) : ZMod L) by
    push_cast; ring, stdAddChar_coe]
  congr 1; push_cast; ring

private lemma finProdFinEquiv_mk_eq {A B q m : ℕ} (hq : q < A) (hm : m < B)
    (hqm : q * B + m < A * B) :
    (⟨q * B + m, hqm⟩ : Fin (A * B)) = finProdFinEquiv (⟨q, hq⟩, ⟨m, hm⟩) := by
  ext
  simp only [finProdFinEquiv_apply_val]
  ring

/-- Explicit `Fin L` complex-exponential sum formula for `ZMod.blockUnnormalizedIDFT`:
for $0 \le q < L$ and $0 \le m < M$,
$(\widetilde{\mathcal{F}}_{L,M}^{-1} X)_{qM + m} =
\sum_{l=0}^{L-1} e^{2\pi i q l / L} X_{lM + m}$. -/
theorem blockUnnormalizedIDFT_eq_sum_fin (X : Fin (L * M) → E)
    {q m : ℕ} (hq : q < L) (hm : m < M)
    (hqm : q * M + m < L * M) :
    blockUnnormalizedIDFT X ⟨q * M + m, hqm⟩ =
      ∑ l : Fin L,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((q : ℂ) * (l.val : ℂ) / (L : ℂ))) •
          X (finProdFinEquiv (l, ⟨m, hm⟩)) := by
  have hidx := finProdFinEquiv_mk_eq hq hm hqm
  have hfinq : (⟨(q : ZMod L).val, (q : ZMod L).val_lt⟩ : Fin L) = ⟨q, hq⟩ :=
    Fin.ext (val_natCast_of_lt hq)
  rw [hidx, ← hfinq, ← blockSlice_apply (blockUnnormalizedIDFT X) (q : ZMod L) ⟨m, hm⟩,
    blockSlice_blockUnnormalizedIDFT, sum_zmod_eq_fin]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfinl : (⟨(l.val : ZMod L).val, (l.val : ZMod L).val_lt⟩ : Fin L) = l :=
    Fin.ext (val_natCast_of_lt l.isLt)
  rw [stdAddChar_natCast_mul_exp_pos q l.val, blockSlice_apply, hfinl]

/-- Explicit `Finset.range L` complex-exponential sum formula for `ZMod.blockUnnormalizedIDFT`. -/
theorem blockUnnormalizedIDFT_eq_sum_range (X : Fin (L * M) → E)
    {q m : ℕ} (hq : q < L) (hm : m < M)
    (hqm : q * M + m < L * M) :
    blockUnnormalizedIDFT X ⟨q * M + m, hqm⟩ =
      ∑ l ∈ Finset.range L,
        if hl : l < L then
          Complex.exp (2 * ↑Real.pi * Complex.I * ((q : ℂ) * (l : ℂ) / (L : ℂ))) •
            X (finProdFinEquiv (⟨l, hl⟩, ⟨m, hm⟩))
        else 0 := by
  rw [blockUnnormalizedIDFT_eq_sum_fin X hq hm hqm, ← Fin.sum_univ_eq_sum_range
    (fun l ↦ if hl : l < L then
      Complex.exp (2 * ↑Real.pi * Complex.I * ((q : ℂ) * (l : ℂ) / (L : ℂ))) •
        X (finProdFinEquiv (⟨l, hl⟩, ⟨m, hm⟩)) else 0)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [l.isLt]

/-- Explicit `Fin L` complex-exponential sum formula for `ZMod.blockIDFT`:
for $0 \le l < L$ and $0 \le m < M$,
$(\mathcal{F}_{L,M}^{-1} Y)_{lM + m} =
L^{-1} \sum_{q=0}^{L-1} e^{2\pi i l q / L} Y_{qM + m}$. -/
theorem blockIDFT_eq_sum_fin (Y : Fin (L * M) → E)
    {l m : ℕ} (hl : l < L) (hm : m < M)
    (hlm : l * M + m < L * M) :
    blockIDFT Y ⟨l * M + m, hlm⟩ =
      (L : ℂ)⁻¹ • ∑ q : Fin L,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((l : ℂ) * (q.val : ℂ) / (L : ℂ))) •
          Y (finProdFinEquiv (q, ⟨m, hm⟩)) := by
  have hidx := finProdFinEquiv_mk_eq hl hm hlm
  have hfinl : (⟨(l : ZMod L).val, (l : ZMod L).val_lt⟩ : Fin L) = ⟨l, hl⟩ :=
    Fin.ext (val_natCast_of_lt hl)
  rw [hidx, ← hfinl, ← blockSlice_apply (blockIDFT Y) (l : ZMod L) ⟨m, hm⟩,
    blockSlice_blockIDFT, invDFT_apply, sum_zmod_eq_fin]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hfinq : (⟨(q.val : ZMod L).val, (q.val : ZMod L).val_lt⟩ : Fin L) = q :=
    Fin.ext (val_natCast_of_lt q.isLt)
  rw [mul_comm (q.val : ZMod L) (l : ZMod L), stdAddChar_natCast_mul_exp_pos l q.val,
    blockSlice_apply, hfinq]

/-- Explicit `Finset.range L` complex-exponential sum formula for `ZMod.blockIDFT`. -/
theorem blockIDFT_eq_sum_range (Y : Fin (L * M) → E)
    {l m : ℕ} (hl : l < L) (hm : m < M)
    (hlm : l * M + m < L * M) :
    blockIDFT Y ⟨l * M + m, hlm⟩ =
      (L : ℂ)⁻¹ • ∑ q ∈ Finset.range L,
        if hq : q < L then
          Complex.exp (2 * ↑Real.pi * Complex.I * ((l : ℂ) * (q : ℂ) / (L : ℂ))) •
            Y (finProdFinEquiv (⟨q, hq⟩, ⟨m, hm⟩))
        else 0 := by
  rw [blockIDFT_eq_sum_fin Y hl hm hlm, ← Fin.sum_univ_eq_sum_range
    (fun q ↦ if hq : q < L then
      Complex.exp (2 * ↑Real.pi * Complex.I * ((l : ℂ) * (q : ℂ) / (L : ℂ))) •
        Y (finProdFinEquiv (⟨q, hq⟩, ⟨m, hm⟩)) else 0)]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [q.isLt]

/-- Explicit `Fin L` complex-exponential sum formula for `ZMod.blockDFT`:
for $0 \le q < L$ and $0 \le m < M$,
$(\mathcal{F}_{L,M} X)_{qM + m} =
\sum_{l=0}^{L-1} e^{-2\pi i l q / L} X_{lM + m}$. -/
theorem blockDFT_eq_sum_fin (X : Fin (L * M) → E)
    {q m : ℕ} (hq : q < L) (hm : m < M)
    (hqm : q * M + m < L * M) :
    blockDFT X ⟨q * M + m, hqm⟩ =
      ∑ l : Fin L,
        Complex.exp (-2 * ↑Real.pi * Complex.I * ((l.val : ℂ) * (q : ℂ) / (L : ℂ))) •
          X (finProdFinEquiv (l, ⟨m, hm⟩)) := by
  have hidx := finProdFinEquiv_mk_eq hq hm hqm
  have hfinq : (⟨(q : ZMod L).val, (q : ZMod L).val_lt⟩ : Fin L) = ⟨q, hq⟩ :=
    Fin.ext (val_natCast_of_lt hq)
  rw [hidx, ← hfinq, ← blockSlice_apply (blockDFT X) (q : ZMod L) ⟨m, hm⟩,
    blockSlice_blockDFT, dft_apply, sum_zmod_eq_fin]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfinl : (⟨(l.val : ZMod L).val, (l.val : ZMod L).val_lt⟩ : Fin L) = l :=
    Fin.ext (val_natCast_of_lt l.isLt)
  rw [stdAddChar_natCast_mul_exp_neg l.val q, blockSlice_apply, hfinl]

/-- Explicit `Finset.range L` complex-exponential sum formula for `ZMod.blockDFT`. -/
theorem blockDFT_eq_sum_range (X : Fin (L * M) → E)
    {q m : ℕ} (hq : q < L) (hm : m < M)
    (hqm : q * M + m < L * M) :
    blockDFT X ⟨q * M + m, hqm⟩ =
      ∑ l ∈ Finset.range L,
        if hl : l < L then
          Complex.exp (-2 * ↑Real.pi * Complex.I * ((l : ℂ) * (q : ℂ) / (L : ℂ))) •
            X (finProdFinEquiv (⟨l, hl⟩, ⟨m, hm⟩))
        else 0 := by
  rw [blockDFT_eq_sum_fin X hq hm hqm, ← Fin.sum_univ_eq_sum_range
    (fun l ↦ if hl : l < L then
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((l : ℂ) * (q : ℂ) / (L : ℂ))) •
        X (finProdFinEquiv (⟨l, hl⟩, ⟨m, hm⟩)) else 0)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [l.isLt]

end BlockTransform

section Parseval

variable {L M : ℕ} [NeZero L] {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
private lemma sum_fin_prod_eq_sum_blockSlice (X : Fin (L * M) → E) :
    ∑ k : Fin (L * M), ‖X k‖ ^ 2 =
      ∑ m : Fin M, ∑ l : ZMod L, ‖blockSlice X l m‖ ^ 2 := by
  have h1 : ∑ k : Fin (L * M), ‖X k‖ ^ 2 =
      ∑ p : Fin L × Fin M, ‖X (finProdFinEquiv p)‖ ^ 2 :=
    (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm
  rw [h1, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_zmod_eq_fin]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfinl : (⟨(l.val : ZMod L).val, (l.val : ZMod L).val_lt⟩ : Fin L) = l :=
    Fin.ext (val_natCast_of_lt l.isLt)
  rw [blockSlice_apply, hfinl]

/-- Exact blockwise Parseval--Plancherel identity for `ZMod.blockDFT`:
$\sum_{k \in \mathrm{Fin}(LM)} \|(\mathcal{F}_{L,M} X)_k\|^2 =
L \sum_{k \in \mathrm{Fin}(LM)} \|X_k\|^2$. -/
theorem sum_norm_blockDFT_sq_eq (X : Fin (L * M) → E) :
    ∑ k : Fin (L * M), ‖blockDFT X k‖ ^ 2 =
      (L : ℝ) * ∑ k : Fin (L * M), ‖X k‖ ^ 2 := by
  rw [sum_fin_prod_eq_sum_blockSlice (blockDFT X), sum_fin_prod_eq_sum_blockSlice X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hslice (q : ZMod L) :
      blockSlice (blockDFT X) q m = 𝓕 (fun l : ZMod L ↦ blockSlice X l m) q :=
    blockSlice_blockDFT X q m
  simp_rw [hslice]
  exact sum_norm_sq_dft (fun l : ZMod L ↦ blockSlice X l m)

/-- Exact blockwise Parseval--Plancherel identity for `ZMod.blockUnnormalizedIDFT`:
$\sum_{k \in \mathrm{Fin}(LM)} \|(\widetilde{\mathcal{F}}_{L,M}^{-1} X)_k\|^2 =
L \sum_{k \in \mathrm{Fin}(LM)} \|X_k\|^2$. -/
theorem sum_norm_blockUnnormalizedIDFT_sq_eq (X : Fin (L * M) → E) :
    ∑ k : Fin (L * M), ‖blockUnnormalizedIDFT X k‖ ^ 2 =
      (L : ℝ) * ∑ k : Fin (L * M), ‖X k‖ ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h := sum_norm_blockDFT_sq_eq (blockUnnormalizedIDFT X)
  rw [blockDFT_blockUnnormalizedIDFT] at h
  have hscale : ∑ k : Fin (L * M), ‖((L : ℂ) • X) k‖ ^ 2 =
      (L : ℝ) ^ 2 * ∑ k : Fin (L * M), ‖X k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, Complex.norm_natCast]
    ring
  rw [hscale] at h
  have hsq : (L : ℝ) ^ 2 * ∑ k : Fin (L * M), ‖X k‖ ^ 2 =
      (L : ℝ) * ((L : ℝ) * ∑ k : Fin (L * M), ‖X k‖ ^ 2) := by ring
  rw [hsq] at h
  exact mul_left_cancel₀ hL h.symm

end Parseval

section SingleBlock

variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- At $L = 1$, the unnormalized blockwise inverse DFT `ZMod.blockUnnormalizedIDFT` is the
identity map on `Fin (1 * M) → E`. -/
@[simp]
theorem blockUnnormalizedIDFT_one_eq_self (X : Fin (1 * M) → E) :
    blockUnnormalizedIDFT X = X := by
  rw [← blockSlice_eq_iff]
  ext q m
  rw [blockSlice_blockUnnormalizedIDFT, sum_zmod_eq_fin, Fin.sum_univ_one]
  have hq : q = 0 := Subsingleton.elim _ _
  simp [hq]

/-- At $L = 1$, the normalized blockwise inverse DFT `ZMod.blockIDFT` is the identity map on
`Fin (1 * M) → E`. -/
@[simp]
theorem blockIDFT_one_eq_self (Y : Fin (1 * M) → E) :
    blockIDFT Y = Y := by
  have h := blockUnnormalizedIDFT_eq_smul_blockIDFT (L := 1) (M := M) Y
  simpa using h.symm

/-- At $L = 1$, the blockwise forward DFT `ZMod.blockDFT` is the identity map on
`Fin (1 * M) → E`. -/
@[simp]
theorem blockDFT_one_eq_self (X : Fin (1 * M) → E) :
    blockDFT X = X := by
  have h := blockDFT_blockIDFT (L := 1) (M := M) X
  rwa [blockIDFT_one_eq_self] at h

end SingleBlock

section RadixTwoMultiplierless

variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

private lemma stdAddChar_zmodTwo_one_one :
    stdAddChar ((1 : ZMod 2) * (1 : ZMod 2)) = (-1 : ℂ) := by
  rw [mul_one, show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, stdAddChar_coe]
  have hexp : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) = ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_pi_mul_I]

private lemma sum_zmodTwo_eq {A : Type*} [AddCommMonoid A] (g : ZMod 2 → A) :
    ∑ l : ZMod 2, g l = g 0 + g 1 :=
  Fin.sum_univ_two g

/-- Multiplierless lower-half butterfly formula for `ZMod.blockUnnormalizedIDFT` at $L = 2$:
for $0 \le m < M$, $(\widetilde{\mathcal{F}}_{2,M}^{-1} X)_m = X_m + X_{M + m}$. -/
theorem blockUnnormalizedIDFT_two_zero (X : Fin (2 * M) → E)
    {m : ℕ} (hm : m < M) (hm0 : 0 * M + m < 2 * M) (hm1 : 1 * M + m < 2 * M) :
    blockUnnormalizedIDFT X ⟨0 * M + m, hm0⟩ =
      X ⟨0 * M + m, hm0⟩ + X ⟨1 * M + m, hm1⟩ := by
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hidx0 : (⟨0 * M + m, hm0⟩ : Fin (2 * M)) =
      finProdFinEquiv (⟨(0 : ZMod 2).val, (0 : ZMod 2).val_lt⟩, ⟨m, hm⟩) :=
    Fin.ext (by simp [hval0])
  have hidx1 : (⟨1 * M + m, hm1⟩ : Fin (2 * M)) =
      finProdFinEquiv (⟨(1 : ZMod 2).val, (1 : ZMod 2).val_lt⟩, ⟨m, hm⟩) :=
    Fin.ext (by simp [hval1, Nat.add_comm])
  rw [hidx0, ← blockSlice_apply (blockUnnormalizedIDFT X) (0 : ZMod 2) ⟨m, hm⟩,
    blockSlice_blockUnnormalizedIDFT, sum_zmodTwo_eq]
  simp only [zero_mul, AddChar.map_zero_eq_one, one_smul, blockSlice_apply]
  rw [← hidx0, ← hidx1]

/-- Multiplierless upper-half butterfly formula for `ZMod.blockUnnormalizedIDFT` at $L = 2$:
for $0 \le m < M$, $(\widetilde{\mathcal{F}}_{2,M}^{-1} X)_{M + m} = X_m - X_{M + m}$. -/
theorem blockUnnormalizedIDFT_two_one (X : Fin (2 * M) → E)
    {m : ℕ} (hm : m < M) (hm0 : 0 * M + m < 2 * M) (hm1 : 1 * M + m < 2 * M) :
    blockUnnormalizedIDFT X ⟨1 * M + m, hm1⟩ =
      X ⟨0 * M + m, hm0⟩ - X ⟨1 * M + m, hm1⟩ := by
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hidx0 : (⟨0 * M + m, hm0⟩ : Fin (2 * M)) =
      finProdFinEquiv (⟨(0 : ZMod 2).val, (0 : ZMod 2).val_lt⟩, ⟨m, hm⟩) :=
    Fin.ext (by simp [hval0])
  have hidx1 : (⟨1 * M + m, hm1⟩ : Fin (2 * M)) =
      finProdFinEquiv (⟨(1 : ZMod 2).val, (1 : ZMod 2).val_lt⟩, ⟨m, hm⟩) :=
    Fin.ext (by simp [hval1, Nat.add_comm])
  rw [hidx1, ← blockSlice_apply (blockUnnormalizedIDFT X) (1 : ZMod 2) ⟨m, hm⟩,
    blockSlice_blockUnnormalizedIDFT, sum_zmodTwo_eq]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_smul, stdAddChar_zmodTwo_one_one, neg_smul,
    sub_eq_add_neg, blockSlice_apply]
  rw [← hidx0, ← hidx1]

/-- Normalized lower-half butterfly formula for `ZMod.blockIDFT` at $L = 2$:
for $0 \le m < M$, $(\mathcal{F}_{2,M}^{-1} Y)_m = \frac{1}{2}(Y_m + Y_{M + m})$. -/
theorem blockIDFT_two_zero (Y : Fin (2 * M) → E)
    {m : ℕ} (hm : m < M) (hm0 : 0 * M + m < 2 * M) (hm1 : 1 * M + m < 2 * M) :
    blockIDFT Y ⟨0 * M + m, hm0⟩ =
      (2 : ℂ)⁻¹ • (Y ⟨0 * M + m, hm0⟩ + Y ⟨1 * M + m, hm1⟩) := by
  have h := blockUnnormalizedIDFT_eq_smul_blockIDFT (L := 2) (M := M) Y
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hat := congrFun h ⟨0 * M + m, hm0⟩
  rw [Pi.smul_apply, Nat.cast_ofNat] at hat
  rw [← blockUnnormalizedIDFT_two_zero Y hm hm0 hm1, hat, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Normalized upper-half butterfly formula for `ZMod.blockIDFT` at $L = 2$:
for $0 \le m < M$, $(\mathcal{F}_{2,M}^{-1} Y)_{M + m} = \frac{1}{2}(Y_m - Y_{M + m})$. -/
theorem blockIDFT_two_one (Y : Fin (2 * M) → E)
    {m : ℕ} (hm : m < M) (hm0 : 0 * M + m < 2 * M) (hm1 : 1 * M + m < 2 * M) :
    blockIDFT Y ⟨1 * M + m, hm1⟩ =
      (2 : ℂ)⁻¹ • (Y ⟨0 * M + m, hm0⟩ - Y ⟨1 * M + m, hm1⟩) := by
  have h := blockUnnormalizedIDFT_eq_smul_blockIDFT (L := 2) (M := M) Y
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hat := congrFun h ⟨1 * M + m, hm1⟩
  rw [Pi.smul_apply, Nat.cast_ofNat] at hat
  rw [← blockUnnormalizedIDFT_two_one Y hm hm0 hm1, hat, smul_smul, inv_mul_cancel₀ h2, one_smul]

end RadixTwoMultiplierless

section Witness

/-- Concrete six-point witness ($L = 3$, $M = 2$, $N = 6$) verifying
`ZMod.blockUnnormalizedIDFT` and exact inversion `ZMod.inv_smul_blockDFT_blockUnnormalizedIDFT`
on a non-power-of-two signal. -/
theorem blockUnnormalizedIDFT_six_witness (X : Fin (3 * 2) → ℂ) :
    blockUnnormalizedIDFT X ⟨0, by decide⟩ =
        X ⟨0, by decide⟩ + X ⟨2, by decide⟩ + X ⟨4, by decide⟩ ∧
      blockUnnormalizedIDFT X ⟨1, by decide⟩ =
        X ⟨1, by decide⟩ + X ⟨3, by decide⟩ + X ⟨5, by decide⟩ ∧
      (3 : ℂ)⁻¹ • blockDFT (blockUnnormalizedIDFT X) = X := by
  refine ⟨?_, ?_, inv_smul_blockDFT_blockUnnormalizedIDFT X⟩
  · have h0 := blockUnnormalizedIDFT_eq_sum_fin X (q := 0) (m := 0) (by decide) (by decide)
      (by decide)
    rw [Fin.sum_univ_three] at h0
    have e0 : finProdFinEquiv ((0 : Fin 3), (⟨0, by decide⟩ : Fin 2)) = ⟨0, by decide⟩ :=
      Fin.ext (by decide)
    have e2 : finProdFinEquiv ((1 : Fin 3), (⟨0, by decide⟩ : Fin 2)) = ⟨2, by decide⟩ :=
      Fin.ext (by decide)
    have e4 : finProdFinEquiv ((2 : Fin 3), (⟨0, by decide⟩ : Fin 2)) = ⟨4, by decide⟩ :=
      Fin.ext (by decide)
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_smul] at h0
    rw [e0, e2, e4] at h0
    exact h0
  · have h1 := blockUnnormalizedIDFT_eq_sum_fin X (q := 0) (m := 1) (by decide) (by decide)
      (by decide)
    rw [Fin.sum_univ_three] at h1
    have e1 : finProdFinEquiv ((0 : Fin 3), (⟨1, by decide⟩ : Fin 2)) = ⟨1, by decide⟩ :=
      Fin.ext (by decide)
    have e3 : finProdFinEquiv ((1 : Fin 3), (⟨1, by decide⟩ : Fin 2)) = ⟨3, by decide⟩ :=
      Fin.ext (by decide)
    have e5 : finProdFinEquiv ((2 : Fin 3), (⟨1, by decide⟩ : Fin 2)) = ⟨5, by decide⟩ :=
      Fin.ext (by decide)
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_smul] at h1
    rw [e1, e3, e5] at h1
    exact h1

end Witness

end ZMod
