/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Computability.Complexity.Clique

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.SpectralThetaApprox
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

/-!
# Monotone Polynomial-Time Separation of Clique and Chromatic Number

Collects the Lovász theta monotonicity and sandwich separation properties for clique versus
colouring, the unconditional `k = 2` base case in `InP`, sharpness at `c = k`, and an unconditional
proof of Tardos's (1988) theorem that a monotone polynomial-time computable function separates
`k`-clique from `(k - 1)`-colourable graphs under standard Lean axioms.

The polynomial-time separator evaluates the bounded spectral relaxation `PaperLib.Circuit.phiTheta`
to additive accuracy `1 / (8 (N² + 1))` using integer-grid projected subgradient descent driven by
exact shifted integer matrix-power iteration on zigzag-encoded `List ℕ` states, then adds Tardos's
edge-count monotonicity bonus `e₂(G) / (2 (N² + 1))` and compares against `k - 1 / 4` using exact
integer arithmetic.

## Main results

* `PaperLib.Circuit.lovaszTheta_compl_embedding_le`: monotonicity of `lovaszTheta Gᶜ` under induced
  subgraph embeddings.
* `PaperLib.Circuit.lovaszTheta_compl_separates_clique_colorable`: `ω(G) ≤ ϑ(Gᶜ) ≤ χ(G)` in
  clique/colouring form.
* `PaperLib.Circuit.exists_monotone_twoClique_oneColorable_in_P`: unconditional base case `k = 2`
  in `Computability.InP SimpleGraph.encodeFinGraph`.
* `PaperLib.Circuit.not_exists_clique_color_separator_eq`: sharpness showing no separator exists for
  `c = k`.
* `PaperLib.Circuit.tardos_monotone_clique_coloring_in_P`: Tardos (1988) monotone polynomial-time
  clique-colouring separator in `Computability.InP Computability.encodeClique`.

## References

* É. Tardos, *The gap between monotone and non-monotone circuit complexity is exponential*,
  Combinatorica **8**(1) (1988), 141–142, `doi:10.1007/BF02122563`.
* M. Grötschel, L. Lovász, and A. Schrijver, *The ellipsoid method and its consequences in
  combinatorial optimization*, Combinatorica **1**(2) (1981), 169–197, `doi:10.1007/BF02579273`.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory **25**(1) (1979),
  1–7, `doi:10.1109/TIT.1979.1055985`.
-/

public section

namespace PaperLib.Circuit

open _root_.Computability PaperLib.Computability
open scoped Matrix

/-! ### 1. Monotonicity and Separation Properties of `ϑ(Gᶜ)` -/

private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : PaperLib.SimpleGraph.lovaszTheta G = 0 := by
  have hemp : G.lovaszThetaSet = ∅ := by
    ext B; simp only [SimpleGraph.mem_lovaszThetaSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, htr, -⟩; simp [Matrix.trace] at htr
  simp [SimpleGraph.lovaszTheta_def, hemp]

private lemma lovaszTheta_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ PaperLib.SimpleGraph.lovaszTheta G := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [lovaszTheta_eq_zero_of_isEmpty]
  · exact (Nat.cast_nonneg G.indepNum).trans (PaperLib.SimpleGraph.indepNum_le_lovaszTheta G)

/-- Induced subgraph embeddings preserve the order on `ϑ(Gᶜ)`: if `f : G₁ ↪g G₂`, then
`lovaszTheta G₁ᶜ ≤ lovaszTheta G₂ᶜ`. -/
theorem lovaszTheta_compl_embedding_le {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ ↪g G₂) :
    PaperLib.SimpleGraph.lovaszTheta G₁ᶜ ≤ PaperLib.SimpleGraph.lovaszTheta G₂ᶜ := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [lovaszTheta_eq_zero_of_isEmpty]; exact lovaszTheta_nonneg G₂ᶜ
  · have hW : Nonempty W := ⟨f (Classical.arbitrary V)⟩
    have hne : G₁ᶜ.lovaszThetaSet.Nonempty := by
      obtain ⟨B₀, hB₀, -⟩ := SimpleGraph.exists_mem_lovaszThetaSet_eq_lovaszTheta G₁ᶜ
      exact ⟨B₀, hB₀⟩
    rw [SimpleGraph.lovaszTheta_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨B, hB, rfl⟩
    let B' : Matrix W W ℝ := fun x y ↦
      if hx : ∃ u : V, f u = x then
        if hy : ∃ v : V, f v = y then B hx.choose hy.choose else 0
      else 0
    have hB'_app (u v : V) : B' (f u) (f v) = B u v := by
      have hx : ∃ u' : V, f u' = f u := ⟨u, rfl⟩
      have hy : ∃ v' : V, f v' = f v := ⟨v, rfl⟩
      simp only [B', dite_eq_left hx, dite_eq_left hy]
      rw [f.injective hx.choose_spec, f.injective hy.choose_spec]
    have hsum_range (g : W → ℝ) (hg : ∀ x, (¬∃ u : V, f u = x) → g x = 0) :
        ∑ x : W, g x = ∑ u : V, g (f u) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun x _ hx ↦ hg x (by
        rintro ⟨u, rfl⟩; exact hx (Finset.mem_image_of_mem f (Finset.mem_univ u))),
        Finset.sum_image fun _ _ _ _ h ↦ f.injective h]
    have hB'_symm : B'.IsHermitian := by
      ext x y; rw [Matrix.conjTranspose_apply, star_trivial]; dsimp only [B']
      by_cases hx : ∃ u : V, f u = x <;> by_cases hy : ∃ v : V, f v = y
      · simp only [dite_eq_left hx, dite_eq_left hy]
        have := congrFun (congrFun hB.1.1 hx.choose) hy.choose
        simpa [Matrix.conjTranspose_apply] using this
      · simp [dite_eq_left hx, dite_eq_right hy]
      · simp [dite_eq_right hx, dite_eq_left hy]
      · simp [dite_eq_right hx, dite_eq_right hy]
    have hB'_psd : B'.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hB'_symm, fun z ↦ ?_⟩
      have hquad : star z ⬝ᵥ B' *ᵥ z = star (z ∘ f) ⬝ᵥ B *ᵥ (z ∘ f) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        rw [hsum_range _ fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by
          simp [B', dite_eq_right hx]]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hsum_range _ fun y hy ↦ by simp [B', dite_eq_right hy]]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hB'_app]; rfl
      rw [hquad]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.1).2 (z ∘ f)
    have hB'_tr : B'.trace = 1 := by
      rw [← hB.2.1]; simp only [Matrix.trace, Matrix.diag_apply]
      rw [hsum_range (fun x ↦ B' x x) fun x hx ↦ by simp [B', dite_eq_right hx]]
      exact Finset.sum_congr rfl fun u _ ↦ hB'_app u u
    have hB'_adj : ∀ x y : W, G₂ᶜ.Adj x y → B' x y = 0 := fun x y hxy ↦ by
      dsimp only [B']; split_ifs with hx hy
      · have huv : G₁ᶜ.Adj hx.choose hy.choose := by
          refine ⟨fun h ↦ hxy.1 ?_, fun hadj ↦ hxy.2 ?_⟩
          · rw [← hx.choose_spec, ← hy.choose_spec, h]
          · rw [← hx.choose_spec, ← hy.choose_spec]; exact f.map_rel_iff.mpr hadj
        exact hB.2.2 _ _ huv
      · rfl
      · rfl
    have hsum_eq : ∑ x : W, ∑ y : W, B' x y = ∑ u : V, ∑ v : V, B u v := by
      rw [hsum_range _ fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [dite_eq_right hx]]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hsum_range _ fun y hy ↦ by simp [dite_eq_right hy]]
      exact Finset.sum_congr rfl fun v _ ↦ hB'_app u v
    dsimp only; rw [← hsum_eq]
    exact SimpleGraph.sum_le_lovaszTheta ⟨hB'_psd, hB'_tr, hB'_adj⟩

/-- Sandwich separation for `ϑ(Gᶜ)`: every `k`-clique forces `k ≤ ϑ(Gᶜ)`, while every `c`-colouring
forces `ϑ(Gᶜ) ≤ c`. -/
theorem lovaszTheta_compl_separates_clique_colorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    ((∃ S : Finset V, G.IsNClique k S) → (k : ℝ) ≤ PaperLib.SimpleGraph.lovaszTheta Gᶜ) ∧
    (G.Colorable k → PaperLib.SimpleGraph.lovaszTheta Gᶜ ≤ (k : ℝ)) := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [lovaszTheta_eq_zero_of_isEmpty]
    refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun _ ↦ Nat.cast_nonneg k⟩
    have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
    have hk0 : k = 0 := by rw [← hS.card_eq, hS0, Finset.card_empty]
    simp [hk0]
  · refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun hcol ↦ ?_⟩
    · have hind : Gᶜ.IsNIndepSet k S := by rwa [SimpleGraph.isNIndepSet_compl]
      have hle : k ≤ Gᶜ.indepNum := by
        rw [← hind.card_eq]; exact hind.isIndepSet.card_le_indepNum
      exact (Nat.cast_le.mpr hle).trans (PaperLib.SimpleGraph.indepNum_le_lovaszTheta Gᶜ)
    · exact SimpleGraph.lovaszTheta_le_of_compl_colorable (by rwa [compl_compl])

/-! ### 2. Polynomial-Time Combinator Helpers and Unconditional `k = 2` Base Case -/

section PolyHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pid [Finite αΓ] : ComputableInPolyTime ea ea id := computableInPolyTime_id ea

private lemma pmodU [Finite αΓ] {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (polyTime_sub hf (polyTime_mul hg (polyTime_div hf hg))).of_eq fun x ↦ by
    have := Nat.div_add_mod (f x) (g x); omega

private lemma paddI {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_int

private lemma psubI {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_int

private lemma pmulI {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_int

private lemma pltI {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_int

private lemma pleI {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_int

private lemma pnatCastI {f : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ (f x : ℤ)) :=
  hf.comp computableInPolyTime_natCast_int

private lemma pcode {f : α → ℤ} (hf : ComputableInPolyTime ea encodeSignedBinaryInt f) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ intToNatCode (f x)) :=
  hf.comp computableInPolyTime_intToNatCode

private lemma pdec {f : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ natCodeToInt (f x)) :=
  hf.comp computableInPolyTime_natCodeToInt

private lemma pgetZ {fl : α → List ℕ} {fi : α → ℕ}
    (hfl : ComputableInPolyTime ea encodeBinaryNatList fl)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ natCodeToInt ((fl x).getD (fi x) 0)) :=
  pdec ((hfl.prodMk hfi).comp computableInPolyTime_getD_binNatList)

private lemma ptruncDiv [Finite αΓ] {fz : α → ℤ} {fd : α → ℕ}
    (hz : ComputableInPolyTime ea encodeSignedBinaryInt fz)
    (hd : ComputableInPolyTime ea encodeBinaryNat fd) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ truncDiv (fz x) (fd x)) := by
  have hq : ComputableInPolyTime ea encodeSignedBinaryInt
      (fun x ↦ (((fz x).natAbs / fd x : ℕ) : ℤ)) :=
    pnatCastI (((hz.comp computableInPolyTime_natAbs_int).prodMk hd).comp
      computableInPolyTime_div_nat_binary)
  exact ((pltI hz (pconst 0)).ite (hq.comp computableInPolyTime_neg_int) hq).of_eq fun x ↦ by
    dsimp only [truncDiv]; by_cases h : fz x < 0 <;> simp [h]

private lemma pclampInt {flo fhi fz : α → ℤ}
    (hlo : ComputableInPolyTime ea encodeSignedBinaryInt flo)
    (hhi : ComputableInPolyTime ea encodeSignedBinaryInt fhi)
    (hz : ComputableInPolyTime ea encodeSignedBinaryInt fz) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ clampInt (flo x) (fhi x) (fz x)) :=
  ((pltI hz hlo).ite hlo ((pltI hhi hz).ite hhi hz)).of_eq fun x ↦ by
    dsimp only [clampInt]; by_cases h1 : fz x < flo x <;> by_cases h2 : fhi x < fz x <;>
      simp [h1, h2]

private lemma getElem?_flatMap_const {γ δ : Type*} {f : γ → List δ} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List γ) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: as, 0, j, hj => by simp [List.getElem?_append_left ((hf a).symm ▸ hj)]
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.fst) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.fst + j.val) false =
      let _ := Classical.decRel G.snd.Adj; decide (G.snd.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.fst) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma finGraph_bits_poly :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma finGraph_numV_poly :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.fst) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private noncomputable def finGraphAdjBit (G : SimpleGraph.FinGraph) (i j : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph G).getD (i * G.fst + j) false

private lemma poly_finGraphAdjBit {α αΓ : Type} {ea : α → List αΓ}
    {fG : α → SimpleGraph.FinGraph} {fi fj : α → ℕ}
    (hG : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fG)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ finGraphAdjBit (fG x) (fi x) (fj x)) :=
  polyTime_list_getD (hG.comp finGraph_bits_poly)
    (polyTime_add (polyTime_mul hi (hG.comp finGraph_numV_poly)) hj)

end PolyHelpers

/-- Unconditional `k = 2` base case: deciding whether a finite graph contains an edge (a `2`-clique
vs. a `1`-colourable graph) is monotone and lies in `InP SimpleGraph.encodeFinGraph`. -/
theorem exists_monotone_twoClique_oneColorable_in_P :
    ∃ T : Set SimpleGraph.FinGraph,
      InP SimpleGraph.encodeFinGraph T ∧
      (∀ (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)), G₁ ≤ G₂ → ⟨n, G₁⟩ ∈ T → ⟨n, G₂⟩ ∈ T) ∧
      (∀ G : SimpleGraph.FinGraph, (G, 2) ∈ cliqueLanguage → G ∈ T) ∧
      (∀ G : SimpleGraph.FinGraph, G.snd.Colorable 1 → G ∉ T) := by
  let hasEdge : SimpleGraph.FinGraph → Bool := fun G ↦
    (List.range (G.fst * G.fst)).any fun idx ↦ (SimpleGraph.encodeFinGraph G).getD idx false
  have hpoly : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool hasEdge :=
    ComputableInPolyTime.exists_lt (polyTime_mul finGraph_numV_poly finGraph_numV_poly)
      (polyTime_list_getD (pfst.comp finGraph_bits_poly) psnd)
  have hiff (G : SimpleGraph.FinGraph) : hasEdge G = true ↔ ∃ u v : Fin G.fst, G.snd.Adj u v := by
    simp only [hasEdge, List.any_eq_true, List.mem_range]; constructor
    · rintro ⟨idx, hidx, hbit⟩
      have hN : 0 < G.fst := by
        by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hidx; simp at hidx
      let u : Fin G.fst := ⟨idx / G.fst, Nat.div_lt_of_lt_mul hidx⟩
      let v : Fin G.fst := ⟨idx % G.fst, Nat.mod_lt idx hN⟩
      have hidx_eq : u.val * G.fst + v.val = idx := by
        dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod idx G.fst
      rw [← hidx_eq, encodeFinGraph_getD_entry] at hbit
      exact ⟨u, v, by simpa using hbit⟩
    · rintro ⟨u, v, huv⟩
      refine ⟨u.val * G.fst + v.val, ?_, ?_⟩
      · have : (u.val + 1) * G.fst ≤ G.fst * G.fst := Nat.mul_le_mul_right _ u.isLt
        rw [Nat.add_one_mul] at this; omega
      · rw [encodeFinGraph_getD_entry]; simp [huv]
  refine ⟨{G | hasEdge G = true}, InP.of_bool_computableInPolyTime hasEdge hpoly, ?_, ?_, ?_⟩
  · intro n G₁ G₂ hle hT
    rw [Set.mem_ofPred_eq, hiff] at hT ⊢; obtain ⟨u, v, huv⟩ := hT; exact ⟨u, v, hle huv⟩
  · intro G hC; rw [Set.mem_ofPred_eq, hiff]
    obtain ⟨S, hScliq, hScard⟩ := hC
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨u, v, hScliq hu hv huv⟩
  · intro G ⟨χ⟩ hT; rw [Set.mem_ofPred_eq, hiff] at hT
    obtain ⟨u, v, huv⟩ := hT; exact χ.valid huv (Subsingleton.elim (χ u) (χ v))

/-- Sharpness at `c = k`: for every `k`, no predicate on `SimpleGraph (Fin k)` can simultaneously
accept all graphs containing a `k`-clique and reject all `k`-colourable graphs. -/
theorem not_exists_clique_color_separator_eq (k : ℕ) :
    ¬ ∃ P : SimpleGraph (Fin k) → Prop,
      (∀ G, (∃ S : Finset (Fin k), G.IsNClique k S) → P G) ∧
      (∀ G, G.Colorable k → ¬ P G) := by
  rintro ⟨P, hcliq, hcol⟩
  exact hcol ⊤ ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩
    (hcliq ⊤ ⟨Finset.univ, fun _ _ _ _ hne ↦ hne, Finset.card_fin k⟩)

/-! ### 3. Flat Zigzag-Encoded Projected Subgradient Algorithm -/

private def execClog2 (N : ℕ) : ℕ :=
  ((List.range N).filter fun k ↦ decide (2 ^ k < N)).length

private lemma execClog2_eq (N : ℕ) : execClog2 N = Nat.clog 2 N := by
  have hle : Nat.clog 2 N ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact Nat.clog_le_of_le_pow (Nat.lt_pow_self one_lt_two).le
  have hfilt : (List.range N).filter (fun k ↦ decide (2 ^ k < N)) = List.range (Nat.clog 2 N) := by
    have hsub : ∀ k < N, decide (2 ^ k < N) = decide (k < Nat.clog 2 N) := fun k _ ↦ by
      simp [Nat.lt_clog_iff_pow_lt one_lt_two]
    have aux : ∀ m : ℕ, m ≤ N →
        (List.range m).filter (fun k ↦ decide (2 ^ k < N)) = List.range (min m (Nat.clog 2 N)) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, ih (by omega), List.filter_cons, List.filter_nil]
        rw [hsub m (by omega)]
        by_cases h : m < Nat.clog 2 N
        · simp [h, min_eq_left (by omega : m ≤ Nat.clog 2 N), List.range_succ]
        · simp [h, min_eq_right (by omega : Nat.clog 2 N ≤ m),
            min_eq_right (by omega : Nat.clog 2 N ≤ m + 1)]
    simpa [min_eq_right hle] using aux N le_rfl
  simp [execClog2, hfilt]

private def sumIntRange (N : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((∑ i ∈ Finset.range N, (f i).toNat : ℕ) : ℤ) -
    ((∑ i ∈ Finset.range N, (-f i).toNat : ℕ) : ℤ)

private lemma sumIntRange_eq (N : ℕ) (f : ℕ → ℤ) :
    sumIntRange N f = ∑ i ∈ Finset.range N, f i := by
  simp only [sumIntRange, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  omega

private lemma poly_sumIntRange {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℤ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeSignedBinaryInt f) :
    ComputableInPolyTime ea encodeSignedBinaryInt
      (fun x ↦ sumIntRange (bound x) (fun i ↦ f (x, i))) :=
  psubI
    (pnatCastI (computableInPolyTime_sum_range_binNat hbound
      (hf.comp computableInPolyTime_toNat_int)))
    (pnatCastI (computableInPolyTime_sum_range_binNat hbound
      ((hf.comp computableInPolyTime_neg_int).comp computableInPolyTime_toNat_int)))

private def vecGet (v : List ℕ) (i : ℕ) : ℤ := natCodeToInt (v.getD i 0)

private def matGet (N : ℕ) (M : List ℕ) (i j : ℕ) : ℤ := natCodeToInt (M.getD (i * N + j) 0)

private def dotFlat (N : ℕ) (u v : List ℕ) : ℤ :=
  sumIntRange N fun i ↦ vecGet u i * vecGet v i

private def mulVecFlat (N : ℕ) (B v : List ℕ) : List ℕ :=
  (List.range N).map fun i ↦ intToNatCode (sumIntRange N fun j ↦ matGet N B i j * vecGet v j)

private def rayNumFlat (N : ℕ) (B v : List ℕ) : ℤ := dotFlat N v (mulVecFlat N B v)

private def rayDenFlat (N : ℕ) (v : List ℕ) : ℤ := dotFlat N v v

private def buildBFlat (N : ℕ) (st : List ℕ) : List ℕ :=
  let Q := subgradParamQ N
  let bound : ℤ := ((Q * N : ℕ) : ℤ)
  let shift : ℤ := ((Q * spectralShift N : ℕ) : ℤ)
  (List.range (N * N)).map fun idx ↦
    let a := clampInt (-bound) bound (natCodeToInt (st.getD (1 + idx) 0))
    intToNatCode (a + if idx / N = idx % N then shift else 0)

private def powerColFlat (N : ℕ) (st : List ℕ) (r : ℕ) : List ℕ :=
  iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
    (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
    ((N, st), r) (powerSteps N)

private def pickBetterFlat (N : ℕ) (B best cand : List ℕ) : List ℕ :=
  if rayNumFlat N B best * rayDenFlat N cand < rayNumFlat N B cand * rayDenFlat N best then cand
  else best

private def bestPowerColFlat (N : ℕ) (st : List ℕ) : List ℕ :=
  iterNatList
    (fun q ↦ pickBetterFlat q.1.1.1 (buildBFlat q.1.1.1 q.1.1.2) q.2
      (powerColFlat q.1.1.1 q.1.1.2 q.1.2))
    (fun x ↦ powerColFlat x.1 x.2 0) (N, st) N

private noncomputable def subgradStepFlat (G : SimpleGraph.FinGraph) (st : List ℕ) : List ℕ :=
  let N := G.fst
  let Q := subgradParamQ N
  let S := subgradParamS N
  let shift : ℤ := ((Q * spectralShift N : ℕ) : ℤ)
  let bound : ℤ := ((Q * N : ℕ) : ℤ)
  let hiEst : ℤ := ((Q * (N * N) : ℕ) : ℤ)
  let bestEst := clampInt 0 hiEst (natCodeToInt (st.getD 0 0))
  let B := buildBFlat N st
  let w := bestPowerColFlat N st
  let num := rayNumFlat N B w
  let den := (rayDenFlat N w).toNat
  let rRaw := truncDiv num den - shift
  let rClamped := clampInt 0 hiEst rRaw
  let bestEst' := if rClamped < bestEst then rClamped else bestEst
  let flatA' := (List.range (N * N)).map fun idx ↦
    let i := idx / N
    let j := idx % N
    if decide (i = j) || finGraphAdjBit G i j then intToNatCode (Q : ℤ)
    else intToNatCode (clampInt (-bound) bound
      (clampInt (-bound) bound (natCodeToInt (st.getD (1 + idx) 0)) -
        truncDiv ((Q : ℤ) * vecGet w i * vecGet w j) (S * den)))
  intToNatCode bestEst' :: flatA'

private def initSubgradFlat (N : ℕ) : List ℕ :=
  let Q := subgradParamQ N
  intToNatCode ((Q * (N * N) : ℕ) : ℤ) ::
    (List.range (N * N)).map fun _ ↦ intToNatCode (Q : ℤ)

private noncomputable def runSubgradFlat (G : SimpleGraph.FinGraph) : List ℕ :=
  iterNatList (fun q ↦ subgradStepFlat q.1.1 q.2) (fun G ↦ initSubgradFlat G.fst) G
    (subgradSteps G.fst)

private noncomputable def edgeCount2Flat (G : SimpleGraph.FinGraph) : ℕ :=
  ((List.range (G.fst * G.fst)).filter fun idx ↦
    (SimpleGraph.encodeFinGraph G).getD idx false).length

private noncomputable def tardosDecider (I : CliqueInstance) : Bool :=
  let G := I.1
  let k := I.2
  let N := G.fst
  if k = 0 then true
  else if N < k then false
  else
    let bestEst := natCodeToInt ((runSubgradFlat G).getD 0 0)
    let M : ℤ := (tardosMod N : ℤ)
    let Q : ℤ := (subgradParamQ N : ℤ)
    let e2 : ℤ := (edgeCount2Flat G : ℤ)
    decide ((4 * (k : ℤ) - 1) * Q * M ≤ (4 * M) * bestEst + (2 * Q) * e2)

/-! ### 4. Polynomial-Time Certificates for `tardosDecider` -/

private lemma poly_tardosMod : ComputableInPolyTime unaryUnit unaryUnit tardosMod :=
  polyTime_add (polyTime_mul pid pid) (pconst 1)

private lemma poly_subgradParamS : ComputableInPolyTime unaryUnit unaryUnit subgradParamS :=
  polyTime_mul (pconst 64) poly_tardosMod

private lemma poly_subgradParamQ : ComputableInPolyTime unaryUnit unaryUnit subgradParamQ :=
  polyTime_mul (polyTime_mul (pconst 64) (polyTime_mul pid (polyTime_mul pid pid)))
    (polyTime_mul poly_subgradParamS poly_subgradParamS) |>.of_eq fun N ↦ by
      simp [subgradParamQ, pow_succ, mul_assoc]

private lemma poly_subgradSteps : ComputableInPolyTime unaryUnit unaryUnit subgradSteps :=
  polyTime_mul (polyTime_mul (pconst 16)
      (polyTime_mul pid (polyTime_mul pid (polyTime_mul pid pid))))
    (polyTime_mul poly_subgradParamS poly_subgradParamS) |>.of_eq fun N ↦ by
      simp [subgradSteps, pow_succ, mul_assoc]

private lemma poly_clog2 : ComputableInPolyTime unaryUnit unaryUnit (Nat.clog 2) :=
  (ComputableInPolyTime.count_lt pid
    (((psnd.comp computableInPolyTime_two_pow_unary_to_binary).prodMk
      (pfst.comp computableInPolyTime_unary_to_binary)).comp
        computableInPolyTime_lt_nat_binary)).of_eq fun N ↦ execClog2_eq N

private lemma poly_powerSteps : ComputableInPolyTime unaryUnit unaryUnit powerSteps :=
  (polyTime_mul
    (polyTime_mul (pconst 384) (polyTime_mul pid (polyTime_mul pid (polyTime_mul pid pid))))
    (polyTime_add (polyTime_mul (pconst 5) poly_clog2) (pconst 10))).of_eq fun N ↦ by
      simp [powerSteps, pow_succ, mul_assoc]

private lemma poly_dotFlat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fN : α → ℕ} {fu fv : α → List ℕ}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hu : ComputableInPolyTime ea encodeBinaryNatList fu)
    (hv : ComputableInPolyTime ea encodeBinaryNatList fv) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ dotFlat (fN x) (fu x) (fv x)) :=
  poly_sumIntRange hN (pmulI (pgetZ (pfst.comp hu) psnd) (pgetZ (pfst.comp hv) psnd))

private lemma poly_mulVecFlat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fN : α → ℕ} {fB fv : α → List ℕ}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hB : ComputableInPolyTime ea encodeBinaryNatList fB)
    (hv : ComputableInPolyTime ea encodeBinaryNatList fv) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ mulVecFlat (fN x) (fB x) (fv x)) :=
  computableInPolyTime_build_binNatList hN
    (pcode (poly_sumIntRange (pfst.comp hN)
      (pmulI
        (pgetZ ((pfst.comp pfst).comp hB)
          (polyTime_add (polyTime_mul (pfst.comp psnd) ((pfst.comp pfst).comp hN)) psnd))
        (pgetZ ((pfst.comp pfst).comp hv) psnd))))

private lemma poly_buildBFlat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fN : α → ℕ} {fst : α → List ℕ}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hst : ComputableInPolyTime ea encodeBinaryNatList fst) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ buildBFlat (fN x) (fst x)) := by
  let enc := encodeProdList ea unaryUnit
  have hN' : ComputableInPolyTime enc unaryUnit (fun q : α × ℕ ↦ fN q.1) := pfst.comp hN
  have hQ : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun q : α × ℕ ↦ (subgradParamQ (fN q.1) : ℤ)) :=
    pnatCastI ((hN'.comp poly_subgradParamQ).comp computableInPolyTime_unary_to_binary)
  have hbd : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun q : α × ℕ ↦ ((subgradParamQ (fN q.1) * fN q.1 : ℕ) : ℤ)) :=
    pnatCastI ((polyTime_mul (hN'.comp poly_subgradParamQ) hN').comp
      computableInPolyTime_unary_to_binary)
  have hsh : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun q : α × ℕ ↦ ((subgradParamQ (fN q.1) * spectralShift (fN q.1) : ℕ) : ℤ)) :=
    pnatCastI ((polyTime_mul (hN'.comp poly_subgradParamQ) (hN'.comp poly_tardosMod)).comp
      computableInPolyTime_unary_to_binary)
  have ha := pclampInt (hbd.comp computableInPolyTime_neg_int) hbd
    (pgetZ (pfst.comp hst) (polyTime_add (pconst 1) psnd))
  have hdiag := polyTime_eq (polyTime_div psnd hN') (pmodU psnd hN')
  exact (computableInPolyTime_build_binNatList (polyTime_mul hN hN)
    (pcode (paddI ha (hdiag.ite hsh (pconst 0))))).of_eq fun x ↦ by
    dsimp only [buildBFlat, Function.comp_apply]
    refine List.map_congr_left fun idx _ ↦ ?_
    by_cases h : idx / fN x = idx % fN x <;> simp [h]

private lemma buildBFlat_natAbs_le (N : ℕ) (st : List ℕ) (i j : ℕ) :
    (matGet N (buildBFlat N st) i j).natAbs ≤ subgradParamQ N * (N * N + N + 1) := by
  dsimp only [matGet, buildBFlat]
  by_cases hlt : i * N + j < N * N
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some, natCodeToInt_intToNatCode]
    have hbd := clampInt_bounds (lo := -((subgradParamQ N * N : ℕ) : ℤ))
      (hi := ((subgradParamQ N * N : ℕ) : ℤ)) (by omega)
      (natCodeToInt (st.getD (1 + (i * N + j)) 0))
    have hq_eq : (subgradParamQ N : ℤ) * ((N * N + N + 1 : ℕ) : ℤ) =
        (subgradParamQ N : ℤ) * (N : ℤ) + (subgradParamQ N : ℤ) * ((N * N + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hq_nn : (0 : ℤ) ≤ (subgradParamQ N : ℤ) * ((N * N + 1 : ℕ) : ℤ) := by positivity
    split_ifs
    · dsimp only [spectralShift]; zify; rw [abs_le]
      push_cast at hq_eq hq_nn hbd ⊢; constructor <;> linarith
    · zify; rw [abs_le]
      push_cast at hq_eq hq_nn hbd ⊢; constructor <;> linarith
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp

private lemma natAbs_sumIntRange_le (N : ℕ) (f : ℕ → ℤ) (B : ℕ)
    (hf : ∀ j < N, (f j).natAbs ≤ B) : (sumIntRange N f).natAbs ≤ N * B := by
  rw [sumIntRange_eq]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.add_one_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (ih fun j hj ↦ hf j (by omega)) (hf N (Nat.lt_succ_self N)))

private lemma powerIter_entry_bound (N : ℕ) (st : List ℕ) (r t : ℕ) :
    let v := iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
      (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
      ((N, st), r) t
    v.length = N ∧
    ∀ x ∈ v, x ≤ 2 * (N * (subgradParamQ N * (N * N + N + 1)) + 1) ^ t + 1 := by
  set M := N * (subgradParamQ N * (N * N + N + 1)) + 1
  suffices h : ∀ t,
      let v := iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
        (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
        ((N, st), r) t
      v.length = N ∧ ∀ i, (vecGet v i).natAbs ≤ M ^ t by
    obtain ⟨hlen, hget⟩ := h t
    refine ⟨hlen, fun x hx ↦ ?_⟩
    rcases t with _ | t
    · rw [iterNatList_zero] at hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_map, List.getElem_range]
      split_ifs
      · exact (intToNatCode_le 1).trans (by simp)
      · exact (intToNatCode_le 0).trans (by simp)
    · rw [iterNatList_succ] at hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hiN : i < N := by simpa only [mulVecFlat, List.length_map, List.length_range] using hi
      have hgi := hget i
      rw [iterNatList_succ, vecGet, List.getD_eq_getElem?_getD] at hgi
      have hge : (mulVecFlat N (buildBFlat N st)
          (iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
            (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
            ((N, st), r) t))[i]?.getD 0 =
          intToNatCode (sumIntRange N fun j ↦ matGet N (buildBFlat N st) i j *
            vecGet (iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
              (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
              ((N, st), r) t) j) := by
        simp only [mulVecFlat, List.getElem?_map, List.getElem?_range hiN, Option.map_some,
          Option.getD_some]
      rw [hge, natCodeToInt_intToNatCode] at hgi
      have hget_eq : (mulVecFlat N (buildBFlat N st)
          (iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
            (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
            ((N, st), r) t))[i] =
          intToNatCode (sumIntRange N fun j ↦ matGet N (buildBFlat N st) i j *
            vecGet (iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
              (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
              ((N, st), r) t) j) := by
        simp only [mulVecFlat, List.getElem_map, List.getElem_range]
      rw [hget_eq]; exact (intToNatCode_le _).trans (by omega)
  intro t; induction t with
  | zero =>
    refine ⟨by simp [iterNatList_zero], fun i ↦ ?_⟩
    by_cases hi : i < N
    · simp only [iterNatList_zero, vecGet, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, natCodeToInt_intToNatCode]
      split_ifs <;> simp
    · rw [iterNatList_zero, vecGet, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]; simp
  | succ t ih =>
    refine ⟨by simp [iterNatList_succ, mulVecFlat], fun i ↦ ?_⟩
    by_cases hi : i < N
    · simp only [iterNatList_succ, mulVecFlat, vecGet, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
        natCodeToInt_intToNatCode]
      have h1 := natAbs_sumIntRange_le N
        (fun j ↦ matGet N (buildBFlat N st) i j * vecGet _ j)
        ((subgradParamQ N * (N * N + N + 1)) * M ^ t) fun j _ ↦ by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (buildBFlat_natAbs_le N st i j) (ih.2 j)
      have h2 : N * (subgradParamQ N * (N * N + N + 1) * M ^ t) ≤ M * M ^ t := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      exact h1.trans (h2.trans_eq (pow_succ' M t).symm)
    · rw [iterNatList_succ, mulVecFlat, vecGet, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]; simp

private lemma two_pow_bound_param (N : ℕ) :
    N * (subgradParamQ N * (N * N + N + 1)) + 1 ≤ 2 ^ (10 * N + 38) := by
  have hQ : subgradParamQ N ≤ 2 ^ 18 * (N + 2) ^ 7 := by
    have h1 : N ^ 3 ≤ (N + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (N * N + 1) ^ 2 ≤ (N + 2) ^ 4 := by
      have : N * N + 1 ≤ (N + 2) ^ 2 := by nlinarith
      exact (Nat.pow_le_pow_left this 2).trans_eq (by ring)
    have h3 : subgradParamQ N = 2 ^ 18 * (N ^ 3 * (N * N + 1) ^ 2) := by
      dsimp only [subgradParamQ, subgradParamS, tardosMod]; ring
    rw [h3]; have := Nat.mul_le_mul h1 h2
    nlinarith [show (N + 2) ^ 3 * (N + 2) ^ 4 = (N + 2) ^ 7 by ring]
  have hN2 : N * (N * N + N + 1) ≤ (N + 2) ^ 3 := by nlinarith
  have hle : N * (subgradParamQ N * (N * N + N + 1)) + 1 ≤ 2 ^ 18 * (N + 2) ^ 10 + 1 := by
    have hmul : N * (N * N + N + 1) * subgradParamQ N ≤ (N + 2) ^ 3 * (2 ^ 18 * (N + 2) ^ 7) :=
      Nat.mul_le_mul hN2 hQ
    nlinarith [show (N + 2) ^ 3 * (2 ^ 18 * (N + 2) ^ 7) = 2 ^ 18 * (N + 2) ^ 10 by ring]
  have h2n : N + 2 ≤ 2 ^ (N + 2) := (Nat.lt_pow_self one_lt_two).le
  have hpow : (N + 2) ^ 10 ≤ 2 ^ (10 * (N + 2)) :=
    (Nat.pow_le_pow_left h2n 10).trans_eq (by rw [← pow_mul, mul_comm])
  have hstep : 2 ^ 18 * (N + 2) ^ 10 ≤ 2 ^ (10 * N + 38) := by
    have := Nat.mul_le_mul_left (2 ^ 18) hpow
    rw [← pow_add] at this; exact this.trans_eq (congrArg (2 ^ ·) (by omega))
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [subgradParamQ, subgradParamS, tardosMod]
  · have hstrict : N * (subgradParamQ N * (N * N + N + 1)) + 1 ≤ 2 ^ 18 * (N + 2) ^ 10 := by
      have h1 : N * (N * N + N + 1) + 1 ≤ (N + 2) ^ 3 := by nlinarith
      have hQ1 : 1 ≤ subgradParamQ N := subgradParamQ_pos hNpos
      have h2 : N * (subgradParamQ N * (N * N + N + 1)) + 1 ≤
          (N * (N * N + N + 1) + 1) * subgradParamQ N := by
        rw [Nat.add_one_mul]; nlinarith [show N * (subgradParamQ N * (N * N + N + 1)) =
          N * (N * N + N + 1) * subgradParamQ N by ring]
      have h3 := Nat.mul_le_mul h1 hQ
      exact h2.trans (h3.trans_eq (by ring))
    exact hstrict.trans hstep

private lemma encodeBinaryNatList_powerIter_le (N : ℕ) (st : List ℕ) (r t : ℕ)
    (ht : t ≤ powerSteps N) :
    let v := iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
      (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
      ((N, st), r) t
    (encodeBinaryNatList v).length ≤
      N * (2 * (384 * N ^ 4 * (5 * N + 10) * (10 * N + 38) + 2) + 2) := by
  set M := N * (subgradParamQ N * (N * N + N + 1)) + 1
  set P := 384 * N ^ 4 * (5 * N + 10)
  have htP : t ≤ P := ht.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.clog_le_of_le_pow
      (Nat.lt_pow_self one_lt_two).le)) 10))
  obtain ⟨hlen, hmem⟩ := powerIter_entry_bound N st r t
  have hH : ∀ x ∈ iterNatList (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
      (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
      ((N, st), r) t, x ≤ 2 * M ^ P + 1 := fun x hx ↦
    (hmem x hx).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by omega : 1 ≤ M) htP)) 1)
  have hlt2 : 2 * M ^ P + 1 < 2 ^ (P * (10 * N + 38) + 2) := by
    have hMP : M ^ P ≤ 2 ^ (P * (10 * N + 38)) :=
      (Nat.pow_le_pow_left (two_pow_bound_param N) P).trans_eq (by rw [← pow_mul, mul_comm])
    have : 2 * M ^ P + 1 ≤ 2 * 2 ^ (P * (10 * N + 38)) + 1 := by omega
    rw [pow_add, pow_two]; have := Nat.one_le_pow (P * (10 * N + 38)) 2 (by decide); omega
  have hlenB := length_encodeBinaryNat_le_of_lt_two_pow (2 * M ^ P + 1) (P * (10 * N + 38) + 2) hlt2
  refine (length_encodeBinaryNatList_le_of_forall_le _ (2 * M ^ P + 1) hH).trans ?_
  rw [hlen]; exact Nat.mul_le_mul_left N (by omega)

private lemma poly_powerColFlat :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit encodeBinaryNatList) unaryUnit)
      encodeBinaryNatList (fun x : (ℕ × List ℕ) × ℕ ↦ powerColFlat x.1.1 x.1.2 x.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit encodeBinaryNatList) unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit (fun x : (ℕ × List ℕ) × ℕ ↦ x.1.1) :=
    pfst.comp pfst
  have hst : ComputableInPolyTime enc encodeBinaryNatList (fun x : (ℕ × List ℕ) × ℕ ↦ x.1.2) :=
    pfst.comp psnd
  have hr : ComputableInPolyTime enc unaryUnit (fun x : (ℕ × List ℕ) × ℕ ↦ x.2) := psnd
  let S : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 2 * (Polynomial.C 384 * Polynomial.X ^ 4 *
      (Polynomial.C 5 * Polynomial.X + Polynomial.C 10) *
      (Polynomial.C 10 * Polynomial.X + Polynomial.C 38) + Polynomial.C 2) + Polynomial.C 2)
  have hinit : ComputableInPolyTime enc encodeBinaryNatList
      (fun x : (ℕ × List ℕ) × ℕ ↦
        (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0)) :=
    (computableInPolyTime_build_binNatList hN
      (pcode ((polyTime_eq psnd (pfst.comp hr)).ite (pconst 1) (pconst 0)))).of_eq fun x ↦ by
      refine List.map_congr_left fun i _ ↦ ?_
      by_cases h : i = x.2 <;> simp [h]
  refine computableInPolyTime_iterate_natList (hN.comp poly_powerSteps) hinit
    (poly_mulVecFlat ((pfst.comp pfst).comp hN)
      (poly_buildBFlat ((pfst.comp pfst).comp hN) ((pfst.comp pfst).comp hst)) psnd)
    S fun x j hj ↦ ?_
  have hNle : x.1.1 ≤ (enc x).length := by
    simp only [enc, length_encodeProdList, length_unaryUnit]; omega
  refine (encodeBinaryNatList_powerIter_le x.1.1 x.1.2 x.2 j hj).trans ?_
  simp only [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  gcongr

private lemma poly_bestPowerColFlat :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNatList) encodeBinaryNatList
      (fun x : ℕ × List ℕ ↦ bestPowerColFlat x.1 x.2) := by
  let enc := encodeProdList unaryUnit encodeBinaryNatList
  let encS := encodeProdList (encodeProdList enc unaryUnit) encodeBinaryNatList
  have hB : ComputableInPolyTime encS encodeBinaryNatList
      (fun q : ((ℕ × List ℕ) × ℕ) × List ℕ ↦ buildBFlat q.1.1.1 q.1.1.2) :=
    poly_buildBFlat ((pfst.comp pfst).comp pfst) ((pfst.comp pfst).comp psnd)
  have hcand : ComputableInPolyTime encS encodeBinaryNatList
      (fun q : ((ℕ × List ℕ) × ℕ) × List ℕ ↦ powerColFlat q.1.1.1 q.1.1.2 q.1.2) :=
    pfst.comp poly_powerColFlat
  have hN : ComputableInPolyTime encS unaryUnit (fun q : ((ℕ × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hstep : ComputableInPolyTime encS encodeBinaryNatList
      (fun q : ((ℕ × List ℕ) × ℕ) × List ℕ ↦
        pickBetterFlat q.1.1.1 (buildBFlat q.1.1.1 q.1.1.2) q.2
          (powerColFlat q.1.1.1 q.1.1.2 q.1.2)) :=
    ((pltI
      (pmulI (poly_dotFlat hN psnd (poly_mulVecFlat hN hB psnd)) (poly_dotFlat hN hcand hcand))
      (pmulI (poly_dotFlat hN hcand (poly_mulVecFlat hN hB hcand))
        (poly_dotFlat hN psnd psnd))).ite hcand psnd).of_eq fun q ↦ by
      dsimp only [pickBetterFlat, rayNumFlat, rayDenFlat, Function.comp_apply]
      by_cases h : dotFlat q.1.1.1 q.2 (mulVecFlat q.1.1.1 (buildBFlat q.1.1.1 q.1.1.2) q.2) *
          dotFlat q.1.1.1 (powerColFlat q.1.1.1 q.1.1.2 q.1.2)
            (powerColFlat q.1.1.1 q.1.1.2 q.1.2) <
          dotFlat q.1.1.1 (powerColFlat q.1.1.1 q.1.1.2 q.1.2)
            (mulVecFlat q.1.1.1 (buildBFlat q.1.1.1 q.1.1.2)
              (powerColFlat q.1.1.1 q.1.1.2 q.1.2)) *
          dotFlat q.1.1.1 q.2 q.2 <;> simp [h]
  let S : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 2 * (Polynomial.C 384 * Polynomial.X ^ 4 *
      (Polynomial.C 5 * Polynomial.X + Polynomial.C 10) *
      (Polynomial.C 10 * Polynomial.X + Polynomial.C 38) + Polynomial.C 2) + Polynomial.C 2)
  refine computableInPolyTime_iterate_natList pfst
    ((pid.prodMk (pconst 0)).comp poly_powerColFlat) hstep S fun x j _ ↦ ?_
  have hex : ∀ k, ∃ r₀, iterNatList
      (fun q ↦ pickBetterFlat q.1.1.1 (buildBFlat q.1.1.1 q.1.1.2) q.2
        (powerColFlat q.1.1.1 q.1.1.2 q.1.2))
      (fun x ↦ powerColFlat x.1 x.2 0) x k = powerColFlat x.1 x.2 r₀ := fun k ↦ by
    induction k with
    | zero => exact ⟨0, iterNatList_zero _ _ _⟩
    | succ k ih =>
      obtain ⟨r₀, hr₀⟩ := ih
      rw [iterNatList_succ, hr₀]
      dsimp only [pickBetterFlat]
      split_ifs
      · exact ⟨k, rfl⟩
      · exact ⟨r₀, rfl⟩
  obtain ⟨r₀, hr₀⟩ := hex j; rw [hr₀]
  have hNle : x.1 ≤ (enc x).length := by simp [enc, length_encodeProdList, length_unaryUnit]
  refine (encodeBinaryNatList_powerIter_le x.1 x.2 r₀ (powerSteps x.1) le_rfl).trans ?_
  simp only [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  gcongr

private lemma poly_subgradStepFlat :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList)
      encodeBinaryNatList (fun p : SimpleGraph.FinGraph × List ℕ ↦ subgradStepFlat p.1 p.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hst : ComputableInPolyTime enc encodeBinaryNatList Prod.snd := psnd
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.fst) := hG.comp finGraph_numV_poly
  have hQ_u := hN.comp poly_subgradParamQ
  have hS_u := hN.comp poly_subgradParamS
  have hQ_b := hQ_u.comp computableInPolyTime_unary_to_binary
  have hS_b := hS_u.comp computableInPolyTime_unary_to_binary
  have hQ_i := pnatCastI hQ_b
  have hsh : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun p : SimpleGraph.FinGraph × List ℕ ↦
        ((subgradParamQ p.1.fst * spectralShift p.1.fst : ℕ) : ℤ)) :=
    pnatCastI ((polyTime_mul hQ_u (hN.comp poly_tardosMod)).comp
      computableInPolyTime_unary_to_binary)
  have hbd := pnatCastI ((polyTime_mul hQ_u hN).comp computableInPolyTime_unary_to_binary)
  have hhi := pnatCastI ((polyTime_mul hQ_u (polyTime_mul hN hN)).comp
    computableInPolyTime_unary_to_binary)
  have hbestEst := pclampInt (pconst 0) hhi (pgetZ hst (pconst 0))
  have hB := poly_buildBFlat hN hst
  have hw := (hN.prodMk hst).comp poly_bestPowerColFlat
  have hnum := poly_dotFlat hN hw (poly_mulVecFlat hN hB hw)
  have hden := (poly_dotFlat hN hw hw).comp computableInPolyTime_toNat_int
  have hrClamped := pclampInt (pconst 0) hhi (psubI (ptruncDiv hnum hden) hsh)
  have hbestEst' := (pltI hrClamped hbestEst).ite hrClamped hbestEst
  let encI := encodeProdList enc unaryUnit
  have hfstI : ComputableInPolyTime encI enc Prod.fst := pfst
  have hsndI : ComputableInPolyTime encI unaryUnit Prod.snd := psnd
  have hNi : ComputableInPolyTime encI unaryUnit (fun q ↦ q.1.1.fst) := hfstI.comp hN
  have hQi := hfstI.comp hQ_i
  have hbdi := hfstI.comp hbd
  have hSden := ((hfstI.comp hS_b).prodMk (hfstI.comp hden)).comp
    computableInPolyTime_mul_nat_binary
  have hi := polyTime_div hsndI hNi
  have hj := pmodU hsndI hNi
  have hpin := (polyTime_eq hi hj).or (poly_finGraphAdjBit (hfstI.comp hG) hi hj)
  have haOld := pclampInt (hbdi.comp computableInPolyTime_neg_int) hbdi
    (pgetZ (hfstI.comp hst) (polyTime_add (pconst 1) hsndI))
  have hgrad := ptruncDiv (pmulI (pmulI hQi (pgetZ (hfstI.comp hw) hi)) (pgetZ (hfstI.comp hw) hj))
    hSden
  have hcell := hpin.ite (pcode hQi)
    (pcode (pclampInt (hbdi.comp computableInPolyTime_neg_int) hbdi (psubI haOld hgrad)))
  have hflatA' := computableInPolyTime_build_binNatList (polyTime_mul hN hN) hcell
  exact (((pcode hbestEst').prodMk hflatA').comp computableInPolyTime_cons_binNatList).of_eq
    fun p ↦ by
      dsimp only [subgradStepFlat, rayNumFlat, rayDenFlat, vecGet, Function.comp_apply]
      refine congrArg₂ List.cons (congrArg intToNatCode ?_) (List.map_congr_left fun idx _ ↦ ?_)
      · simp
      · simp

private lemma subgradState_entry_bound (G : SimpleGraph.FinGraph) (t : ℕ) :
    let st := iterNatList (fun q ↦ subgradStepFlat q.1.1 q.2) (fun G ↦ initSubgradFlat G.fst) G t
    st.length = 1 + G.fst * G.fst ∧
    ∀ x ∈ st, x ≤ 2 * (subgradParamQ G.fst * (G.fst * G.fst)) + 1 := by
  set N := G.fst; set Q := subgradParamQ N
  have hclamp_abs (lo hi : ℤ) (B : ℕ) (h1 : -(B : ℤ) ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ (B : ℤ))
      (z : ℤ) : (clampInt lo hi z).natAbs ≤ B := by
    have := clampInt_bounds h2 z; zify; rw [abs_le]; constructor <;> linarith
  cases t with
  | zero =>
    refine ⟨by simp [iterNatList_zero, initSubgradFlat]; dsimp only [N]; omega, fun x hx ↦ ?_⟩
    simp only [iterNatList_zero, initSubgradFlat, List.mem_cons, List.mem_map, List.mem_range] at hx
    rcases hx with rfl | ⟨_, _, rfl⟩
    · refine (intToNatCode_le _).trans ?_; dsimp only [Q, N]; simp only [Int.natAbs_natCast]; omega
    · refine (intToNatCode_le _).trans ?_
      simp only [Int.natAbs_natCast]
      rcases Nat.eq_zero_or_pos N with hN0 | hN
      · change 2 * subgradParamQ N + 1 ≤ 2 * (Q * (N * N)) + 1; simp [Q, subgradParamQ, hN0]
      · have : 1 ≤ N * N := Nat.mul_pos hN hN; change 2 * Q + 1 ≤ 2 * (Q * (N * N)) + 1; nlinarith
  | succ t =>
    refine ⟨by simp [iterNatList_succ, subgradStepFlat]; dsimp only [N]; omega, fun x hx ↦ ?_⟩
    simp only [iterNatList_succ, subgradStepFlat, List.mem_cons, List.mem_map, List.mem_range] at hx
    rcases hx with rfl | ⟨idx, hidx, rfl⟩
    · refine (intToNatCode_le _).trans ?_
      split_ifs <;> exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (hclamp_abs _ _ (Q * (N * N)) (by omega) (by omega) le_rfl _)) 1
    · have hN : 0 < N := by
        by_contra h0; push Not at h0
        have hN0 : G.fst = 0 := Nat.le_zero.mp h0; rw [hN0] at hidx; simp at hidx
      split_ifs
      · refine (intToNatCode_le _).trans ?_
        simp only [Int.natAbs_natCast]
        have : 1 ≤ N * N := Nat.mul_pos hN hN; change 2 * Q + 1 ≤ 2 * (Q * (N * N)) + 1; nlinarith
      · refine (intToNatCode_le _).trans ?_
        have hle : Q * N ≤ Q * (N * N) := Nat.mul_le_mul_left Q (by nlinarith)
        have hneg : -((Q * (N * N) : ℕ) : ℤ) ≤ -((subgradParamQ G.fst * G.fst : ℕ) : ℤ) :=
          neg_le_neg (by exact_mod_cast hle)
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
          (hclamp_abs _ _ (Q * (N * N)) hneg (by omega) (by exact_mod_cast hle) _)) 1

private lemma poly_runSubgradFlat :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBinaryNatList runSubgradFlat := by
  have hN := finGraph_numV_poly
  have hQ_i := pnatCastI ((hN.comp poly_subgradParamQ).comp computableInPolyTime_unary_to_binary)
  have hhi := pnatCastI ((polyTime_mul (hN.comp poly_subgradParamQ) (polyTime_mul hN hN)).comp
    computableInPolyTime_unary_to_binary)
  have hinit : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBinaryNatList
      (fun G ↦ initSubgradFlat G.fst) :=
    ((pcode hhi).prodMk
      (computableInPolyTime_build_binNatList (polyTime_mul hN hN) (pfst.comp (pcode hQ_i)))).comp
      computableInPolyTime_cons_binNatList
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList (fun q ↦ subgradStepFlat q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp poly_subgradStepFlat
  let S : Polynomial ℕ :=
    (Polynomial.C 1 + Polynomial.X) *
      (Polynomial.C 2 * (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) + Polynomial.C 2)
  refine computableInPolyTime_iterate_natList (hN.comp poly_subgradSteps) hinit hstep S
    fun G j _ ↦ ?_
  set N := G.fst
  obtain ⟨hlen, hmem⟩ := subgradState_entry_bound G j
  have hlt2 : 2 * (subgradParamQ N * (N * N)) + 1 < 2 ^ (10 * N + 40) := by
    have h1 := two_pow_bound_param N
    have h2 : subgradParamQ N * (N * N) ≤ N * (subgradParamQ N * (N * N + N + 1)) := by
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · rw [hN0]; simp
      · have : N * N ≤ N * (N * N + N + 1) := by nlinarith
        calc subgradParamQ N * (N * N) ≤ subgradParamQ N * (N * (N * N + N + 1)) :=
              Nat.mul_le_mul_left _ this
          _ = N * (subgradParamQ N * (N * N + N + 1)) := by ring
    have hpow : 2 ^ (10 * N + 40) = 4 * 2 ^ (10 * N + 38) := by
      rw [show 10 * N + 40 = (10 * N + 38) + 2 by omega, pow_add]; ring
    have := Nat.one_le_pow (10 * N + 38) 2 (by decide); omega
  have hlenB := length_encodeBinaryNat_le_of_lt_two_pow _ (10 * N + 40) hlt2
  refine (length_encodeBinaryNatList_le_of_forall_le _ _ hmem).trans ?_
  rw [hlen, SimpleGraph.length_encodeFinGraph]
  have hNle : N ≤ N * N := by rcases N with _ | m <;> simp [Nat.succ_mul]
  simp only [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have : 2 * (encodeBinaryNat (2 * (subgradParamQ N * (N * N)) + 1)).length + 2 ≤
      2 * (10 * (N * N) + 40) + 2 := by omega
  exact Nat.mul_le_mul_left (1 + N * N) this

private lemma poly_edgeCount2Flat :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit edgeCount2Flat :=
  ComputableInPolyTime.count_lt (polyTime_mul finGraph_numV_poly finGraph_numV_poly)
    (polyTime_list_getD (pfst.comp finGraph_bits_poly) psnd)

private lemma poly_tardosDecider :
    ComputableInPolyTime encodeClique encodeBool tardosDecider := by
  have hG : ComputableInPolyTime encodeClique SimpleGraph.encodeFinGraph Prod.fst :=
    computableInPolyTime_graph_clique
  have hk : ComputableInPolyTime encodeClique unaryUnit Prod.snd :=
    computableInPolyTime_target_clique
  have hN : ComputableInPolyTime encodeClique unaryUnit (fun I ↦ I.1.fst) :=
    computableInPolyTime_numVertices_clique
  have hbest := pgetZ (hG.comp poly_runSubgradFlat) (pconst 0)
  have hM := pnatCastI ((hN.comp poly_tardosMod).comp computableInPolyTime_unary_to_binary)
  have hQ := pnatCastI ((hN.comp poly_subgradParamQ).comp computableInPolyTime_unary_to_binary)
  have he2 := pnatCastI ((hG.comp poly_edgeCount2Flat).comp computableInPolyTime_unary_to_binary)
  have hki := pnatCastI (hk.comp computableInPolyTime_unary_to_binary)
  have hlhs := pmulI (pmulI (psubI (pmulI (pconst 4) hki) (pconst 1)) hQ) hM
  have hrhs := paddI (pmulI (pmulI (pconst 4) hM) hbest) (pmulI (pmulI (pconst 2) hQ) he2)
  exact ((polyTime_eq hk (pconst 0)).ite (pconst true)
    ((polyTime_lt hN hk).ite (pconst false) (pleI hlhs hrhs))).of_eq fun I ↦ by
      dsimp only [tardosDecider]; by_cases h1 : I.2 = 0 <;> by_cases h2 : I.1.fst < I.2 <;>
        simp [h1, h2]

/-! ### 5. Connecting `runSubgradFlat` to `phiTheta` and Proving Tardos's Theorem -/

private lemma dotFlat_eq {N : ℕ} (u v : List ℕ) :
    dotFlat N u v =
      dotProduct (fun i : Fin N ↦ vecGet u i.val) (fun i : Fin N ↦ vecGet v i.val) := by
  rw [dotFlat, sumIntRange_eq, dotProduct,
    Fin.sum_univ_eq_sum_range (fun i ↦ vecGet u i * vecGet v i)]

private lemma vecGet_mulVecFlat {N : ℕ} (B v : List ℕ) (i : Fin N) :
    vecGet (mulVecFlat N B v) i.val =
      ((Matrix.of fun r c : Fin N ↦ matGet N B r.val c.val) *ᵥ
        (fun c : Fin N ↦ vecGet v c.val)) i := by
  simp only [vecGet, mulVecFlat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, natCodeToInt_intToNatCode,
    sumIntRange_eq, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact (Fin.sum_univ_eq_sum_range
    (fun j ↦ matGet N B i.val j * natCodeToInt (v[j]?.getD 0)) N).symm

private lemma powerColFlat_eq {N : ℕ} (st : List ℕ) (r : Fin N) :
    let Bint : Matrix (Fin N) (Fin N) ℤ :=
      Matrix.of fun i j ↦ matGet N (buildBFlat N st) i.val j.val
    (fun i : Fin N ↦ vecGet (powerColFlat N st r.val) i.val) =
      (Bint ^ powerSteps N) *ᵥ Pi.single r (1 : ℤ) := by
  intro Bint
  suffices h : ∀ t : ℕ,
      (fun i : Fin N ↦ vecGet (iterNatList
        (fun q ↦ mulVecFlat q.1.1.1.1 (buildBFlat q.1.1.1.1 q.1.1.1.2) q.2)
        (fun x ↦ (List.range x.1.1).map fun i ↦ intToNatCode (if i = x.2 then 1 else 0))
        ((N, st), r.val) t) i.val) = (Bint ^ t) *ᵥ Pi.single r (1 : ℤ) from h (powerSteps N)
  intro t; induction t with
  | zero =>
    ext i; simp only [iterNatList_zero, vecGet, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, natCodeToInt_intToNatCode,
      pow_zero, Matrix.one_mulVec, Pi.single_apply, Fin.ext_iff]
  | succ t ih =>
    ext i; simp only [iterNatList_succ]
    rw [vecGet_mulVecFlat, ih, pow_succ', Matrix.mulVec_mulVec]

private lemma bestPowerColFlat_spec {N : ℕ} (hN : 0 < N) (st : List ℕ)
    (hpos : ∀ r : Fin N, 0 < rayDenFlat N (powerColFlat N st r.val)) :
    let B := buildBFlat N st
    let best := bestPowerColFlat N st
    (∃ r : Fin N, best = powerColFlat N st r.val) ∧
    0 < rayDenFlat N best ∧
    ∀ r : Fin N,
      rayNumFlat N B (powerColFlat N st r.val) * rayDenFlat N best ≤
        rayNumFlat N B best * rayDenFlat N (powerColFlat N st r.val) := by
  set B := buildBFlat N st
  suffices h : ∀ k ≤ N,
      let best := iterNatList
        (fun q ↦ pickBetterFlat q.1.1.1 (buildBFlat q.1.1.1 q.1.1.2) q.2
          (powerColFlat q.1.1.1 q.1.1.2 q.1.2))
        (fun x ↦ powerColFlat x.1 x.2 0) (N, st) k
      (∃ r : Fin N, best = powerColFlat N st r.val) ∧
      0 < rayDenFlat N best ∧
      ∀ (r : Fin N), r.val < k →
        rayNumFlat N B (powerColFlat N st r.val) * rayDenFlat N best ≤
          rayNumFlat N B best * rayDenFlat N (powerColFlat N st r.val) by
    obtain ⟨h1, h2, h3⟩ := h N le_rfl; exact ⟨h1, h2, fun r ↦ h3 r r.isLt⟩
  intro k hk; induction k with
  | zero =>
    rw [iterNatList_zero]
    exact ⟨⟨⟨0, hN⟩, rfl⟩, hpos ⟨0, hN⟩, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set prev := iterNatList
      (fun q ↦ pickBetterFlat q.1.1.1 (buildBFlat q.1.1.1 q.1.1.2) q.2
        (powerColFlat q.1.1.1 q.1.1.2 q.1.2))
      (fun x ↦ powerColFlat x.1 x.2 0) (N, st) k
    set cand := powerColFlat N st k
    have hcand_pos : 0 < rayDenFlat N cand := hpos ⟨k, hk⟩
    rw [iterNatList_succ]
    let best' := pickBetterFlat N B prev cand
    change (∃ r : Fin N, best' = powerColFlat N st r.val) ∧ 0 < rayDenFlat N best' ∧
      ∀ (r : Fin N), r.val < k + 1 →
        rayNumFlat N B (powerColFlat N st r.val) * rayDenFlat N best' ≤
          rayNumFlat N B best' * rayDenFlat N (powerColFlat N st r.val)
    dsimp only [best', pickBetterFlat]
    split_ifs with hlt
    · refine ⟨⟨⟨k, hk⟩, rfl⟩, hcand_pos, fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrk | hreq
      · have hprev := h3 r hrk
        have hstep : rayNumFlat N B (powerColFlat N st r.val) * rayDenFlat N prev *
              rayDenFlat N cand ≤
            rayNumFlat N B cand * rayDenFlat N (powerColFlat N st r.val) * rayDenFlat N prev := by
          have hA := mul_le_mul_of_nonneg_right hprev hcand_pos.le
          have hB := mul_le_mul_of_nonneg_right hlt.le (hpos r).le
          linarith
        have hmul : rayNumFlat N B (powerColFlat N st r.val) * rayDenFlat N cand *
              rayDenFlat N prev ≤
            rayNumFlat N B cand * rayDenFlat N (powerColFlat N st r.val) * rayDenFlat N prev := by
          linarith
        exact le_of_mul_le_mul_right hmul h2
      · rw [hreq]
    · refine ⟨h1, h2, fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrk | hreq
      · exact h3 r hrk
      · rw [hreq]; exact le_of_not_gt hlt

private lemma runSubgradFlat_approx_phiTheta (G : SimpleGraph.FinGraph) (hN : 0 < G.fst) :
    let N := G.fst
    |(natCodeToInt ((runSubgradFlat G).getD 0 0) : ℝ) / (subgradParamQ N : ℝ) -
      phiTheta hN G.snd| ≤ 1 / (8 * (tardosMod N : ℝ)) := by
  classical
  set N := G.fst; set Q := subgradParamQ N; set S := subgradParamS N
  let st : ℕ → List ℕ := fun t ↦
    iterNatList (fun q ↦ subgradStepFlat q.1.1 q.2) (fun G ↦ initSubgradFlat G.fst) G t
  let Aint : ℕ → Matrix (Fin N) (Fin N) ℤ := fun t ↦
    Matrix.of fun i j ↦ natCodeToInt ((st t).getD (1 + (i.val * N + j.val)) 0)
  let bestEst : ℕ → ℤ := fun t ↦ natCodeToInt ((st t).getD 0 0)
  have hA0 : Aint 0 = Matrix.of fun _ _ ↦ (Q : ℤ) := by
    ext i j; have hlt : i.val * N + j.val < N * N := by
      have : (i.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N i.isLt
      rw [Nat.add_one_mul] at this; omega
    dsimp only [Aint, st, Matrix.of_apply]
    rw [iterNatList_zero, initSubgradFlat,
      show 1 + (i.val * N + j.val) = (i.val * N + j.val) + 1 by omega, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some, natCodeToInt_intToNatCode]; rfl
  have hB0 : bestEst 0 = ((Q * (N * N) : ℕ) : ℤ) := by
    dsimp only [bestEst, st, Q, N]; simp [iterNatList_zero, initSubgradFlat]
  have hbest_bnds : ∀ t, 0 ≤ bestEst t ∧ bestEst t ≤ ((Q * (N * N) : ℕ) : ℤ) := fun t ↦ by
    cases t with
    | zero => rw [hB0]; exact ⟨by positivity, le_rfl⟩
    | succ t =>
      simp only [bestEst, st, iterNatList_succ, subgradStepFlat, List.getD_cons_zero,
        natCodeToInt_intToNatCode]
      have hc (z : ℤ) := clampInt_bounds (lo := 0) (hi := ((Q * (N * N) : ℕ) : ℤ)) (by omega) z
      split_ifs <;> exact hc _
  have hstep : ∀ t < subgradSteps N,
      ∀ hA : (Matrix.of fun i j ↦ (Aint t i j : ℝ) / (Q : ℝ)) ∈ feasibleMatrixSet G.snd,
      ∃ w : Fin N → ℤ,
        0 < dotProduct w w ∧
        (lambdaMax hN _ hA.1 - 1 / (S : ℝ) ≤
          ((dotProduct w ((Aint t + ((Q * spectralShift N : ℕ) : ℤ) •
            (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w) : ℤ) : ℝ) /
            ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) - (spectralShift N : ℝ)) ∧
        (((dotProduct w ((Aint t + ((Q * spectralShift N : ℕ) : ℤ) •
            (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w) : ℤ) : ℝ) /
            ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) - (spectralShift N : ℝ) ≤
          lambdaMax hN _ hA.1) ∧
        (Aint (t + 1) = Matrix.of fun i j ↦
          if i = j ∨ G.snd.Adj i j then (Q : ℤ)
          else clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ)
            (Aint t i j - truncDiv ((Q : ℤ) * w i * w j) (S * (dotProduct w w).toNat))) ∧
        (let rEst := truncDiv (dotProduct w ((Aint t + ((Q * spectralShift N : ℕ) : ℤ) •
              (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w)) (dotProduct w w).toNat -
            ((Q * spectralShift N : ℕ) : ℤ);
          bestEst (t + 1) = min (bestEst t) rEst) := by
    intro t _ hA
    have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (subgradParamQ_pos hN)
    have hA_bd (i j : Fin N) :
        -((Q * N : ℕ) : ℤ) ≤ Aint t i j ∧ Aint t i j ≤ ((Q * N : ℕ) : ℤ) := by
      have habs : |(Aint t i j : ℝ) / (Q : ℝ)| ≤ (N : ℝ) := hA.2.2.2 i j
      rw [abs_div, abs_of_pos hQpos, div_le_iff₀ hQpos] at habs
      have ⟨h1, h2⟩ := abs_le.mp habs
      exact ⟨by exact_mod_cast (by push_cast; linarith : (-(Q * N : ℤ) : ℝ) ≤ (Aint t i j : ℝ)),
        by exact_mod_cast (by push_cast; linarith : (Aint t i j : ℝ) ≤ ((Q * N : ℕ) : ℝ))⟩
    set Bint : Matrix (Fin N) (Fin N) ℤ :=
      Aint t + ((Q * spectralShift N : ℕ) : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)
    have hB_eq (i j : Fin N) : matGet N (buildBFlat N (st t)) i.val j.val = Bint i j := by
      have hlt : i.val * N + j.val < N * N := by
        have : (i.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N i.isLt
        rw [Nat.add_one_mul] at this; omega
      have hdiv : (i.val * N + j.val) / N = i.val := by
        rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * N + j.val) % N = j.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      dsimp only [matGet, buildBFlat]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
      simp only [Option.map_some, Option.getD_some, natCodeToInt_intToNatCode, hdiv, hmod]
      change clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ) (Aint t i j) + _ = _
      rw [clampInt_eq_self (hA_bd i j).1 (hA_bd i j).2]
      simp only [Bint, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.ext_iff]
      split_ifs <;> ring
    have hBmat :
        (Matrix.of fun i j : Fin N ↦ matGet N (buildBFlat N (st t)) i.val j.val) = Bint := by
      ext i j; exact hB_eq i j
    obtain ⟨hpow_pos, hpow_hi, ⟨rStar, hpow_lo⟩⟩ :=
      powerIter_rayleigh_ge hN (subgradParamQ_pos hN) hA
    have hden_eq (v : List ℕ) :
        rayDenFlat N v =
          dotProduct (fun i : Fin N ↦ vecGet v i.val) (fun i : Fin N ↦ vecGet v i.val) :=
      dotFlat_eq v v
    have hnum_eq (v : List ℕ) :
        rayNumFlat N (buildBFlat N (st t)) v =
          dotProduct (fun i : Fin N ↦ vecGet v i.val) (Bint *ᵥ fun i : Fin N ↦ vecGet v i.val) := by
      rw [rayNumFlat, dotFlat_eq]; congr 1; ext i; rw [vecGet_mulVecFlat, hBmat]
    have hpow_col_pos (r : Fin N) : 0 < rayDenFlat N (powerColFlat N (st t) r.val) := by
      rw [hden_eq, powerColFlat_eq, hBmat]; exact hpow_pos r
    obtain ⟨⟨rBest, hrBest⟩, hbest_pos, hbest_ge⟩ := bestPowerColFlat_spec hN (st t) hpow_col_pos
    set wList := bestPowerColFlat N (st t)
    set w : Fin N → ℤ := fun i ↦ vecGet wList i.val
    have hw_eq : w = (Bint ^ powerSteps N) *ᵥ Pi.single rBest (1 : ℤ) := by
      ext i; simp only [w, wList, hrBest]
      exact congrFun ((powerColFlat_eq (st t) rBest).trans (by rw [hBmat])) i
    have hw_pos : 0 < dotProduct w w := by rw [← hden_eq]; exact hbest_pos
    have hray_hi : ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) /
        ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) - (spectralShift N : ℝ) ≤ lambdaMax hN _ hA.1 := by
      rw [hw_eq]; exact hpow_hi rBest
    have hray_lo : lambdaMax hN _ hA.1 - 1 / (S : ℝ) ≤
        ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) -
          (spectralShift N : ℝ) := by
      refine hpow_lo.trans ?_
      have hge := hbest_ge rStar
      rw [hnum_eq, hnum_eq, hden_eq, hden_eq] at hge
      have hstar_eq : (fun i : Fin N ↦ vecGet (powerColFlat N (st t) rStar.val) i.val) =
          (Bint ^ powerSteps N) *ᵥ Pi.single rStar (1 : ℤ) := by
        rw [powerColFlat_eq, hBmat]
      rw [hstar_eq] at hge
      have hgeR : (((dotProduct ((Bint ^ powerSteps N) *ᵥ Pi.single rStar 1)
            (Bint *ᵥ ((Bint ^ powerSteps N) *ᵥ Pi.single rStar 1)) : ℤ) : ℝ) *
            ((dotProduct w w : ℤ) : ℝ)) ≤
          ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) *
            ((dotProduct ((Bint ^ powerSteps N) *ᵥ Pi.single rStar 1)
              ((Bint ^ powerSteps N) *ᵥ Pi.single rStar 1) : ℤ) : ℝ) := by exact_mod_cast hge
      have hd1 : (0 : ℝ) < (dotProduct ((Bint ^ powerSteps N) *ᵥ Pi.single rStar 1)
          ((Bint ^ powerSteps N) *ᵥ Pi.single rStar 1) : ℤ) := by exact_mod_cast hpow_pos rStar
      have hd2 : (0 : ℝ) < (dotProduct w w : ℤ) := by exact_mod_cast hw_pos
      refine sub_le_sub_right ?_ _
      rw [div_le_div_iff₀ (mul_pos hQpos hd1) (mul_pos hQpos hd2)]
      nlinarith
    have hprog := subgrad_step_progress hN (Aint t) w hA hw_pos hray_lo hray_hi
    refine ⟨w, hw_pos, hray_lo, hray_hi, ?_, ?_⟩
    · ext i j
      have hlt : i.val * N + j.val < N * N := by
        have : (i.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N i.isLt
        rw [Nat.add_one_mul] at this; omega
      have hdiv : (i.val * N + j.val) / N = i.val := by
        rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * N + j.val) % N = j.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      dsimp only [Aint, Matrix.of_apply]
      rw [show st (t + 1) = subgradStepFlat G (st t) from iterNatList_succ _ _ G t]
      dsimp only [subgradStepFlat]
      rw [show 1 + (i.val * N + j.val) = (i.val * N + j.val) + 1 by omega, List.getD_cons_succ,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
      simp only [Option.map_some, Option.getD_some]
      rw [show (i.val * N + j.val) / G.fst = i.val from hdiv,
        show (i.val * N + j.val) % G.fst = j.val from hmod]
      have hadj : (decide (i.val = j.val) || finGraphAdjBit G i.val j.val) =
          decide (i = j ∨ G.snd.Adj i j) := by
        simp only [finGraphAdjBit, encodeFinGraph_getD_entry G i j, Fin.ext_iff]
        by_cases h1 : i.val = j.val <;> by_cases h2 : G.snd.Adj i j <;> simp [h1, h2]
      rw [hadj]
      by_cases hpin : i = j ∨ G.snd.Adj i j
      · simp only [hpin, decide_true, ↓reduceIte, natCodeToInt_intToNatCode]; rfl
      · simp only [hpin, decide_false, Bool.false_eq_true, ↓reduceIte, natCodeToInt_intToNatCode]
        change clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ)
            (clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ) (Aint t i j) -
              truncDiv ((Q : ℤ) * w i * w j) (S * (rayDenFlat N wList).toNat)) = _
        rw [clampInt_eq_self (hA_bd i j).1 (hA_bd i j).2, hden_eq]
        dsimp only [Aint, Matrix.of_apply]
        rw [show 1 + (i.val * N + j.val) = i.val * N + j.val + 1 by omega]
    · dsimp only [bestEst]
      rw [show st (t + 1) = subgradStepFlat G (st t) from iterNatList_succ _ _ G t]
      dsimp only [subgradStepFlat]
      rw [List.getD_cons_zero, natCodeToInt_intToNatCode]
      change (if clampInt 0 ((Q * (N * N) : ℕ) : ℤ)
          (truncDiv (rayNumFlat N (buildBFlat N (st t)) wList) (rayDenFlat N wList).toNat -
            ((Q * spectralShift N : ℕ) : ℤ)) <
          clampInt 0 ((Q * (N * N) : ℕ) : ℤ) (bestEst t) then _ else _) = _
      rw [clampInt_eq_self (hbest_bnds t).1 (hbest_bnds t).2, hnum_eq, hden_eq,
        clampInt_eq_self hprog.2.1.1 hprog.2.1.2]
      dsimp only [bestEst, Q, Bint]; simp only [min_def]; split_ifs <;> omega
  exact subgradIter_approx_phiTheta hN Aint bestEst hA0 hB0 hstep

private lemma edgeCount2Flat_eq_card (G : SimpleGraph.FinGraph) [DecidableRel G.snd.Adj] :
    edgeCount2Flat G =
      (Finset.univ.filter fun p : Fin G.fst × Fin G.fst ↦ G.snd.Adj p.1 p.2).card := by
  dsimp only [edgeCount2Flat]
  rcases Nat.eq_zero_or_pos G.fst with h0 | hN
  · rcases G with ⟨_, g⟩; cases h0; simp
  · have hbij : (Finset.univ.filter fun p : Fin G.fst × Fin G.fst ↦ G.snd.Adj p.1 p.2).card =
        ((Finset.range (G.fst * G.fst)).filter fun idx ↦
          (SimpleGraph.encodeFinGraph G).getD idx false = true).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.val * G.fst + p.2.val) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hp ⊢
        refine ⟨by
          have : (p.1.val + 1) * G.fst ≤ G.fst * G.fst := Nat.mul_le_mul_right _ p.1.isLt
          rw [Nat.add_one_mul] at this; omega, ?_⟩
        rw [encodeFinGraph_getD_entry]; simp [hp]
      · intro p₁ _ p₂ _ h
        have h1 : p₁.1.val = p₂.1.val := by
          have := congrArg (· / G.fst) h
          simpa [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt p₁.2.isLt,
            Nat.div_eq_of_lt p₂.2.isLt] using this
        have h2 : p₁.2.val = p₂.2.val := by
          have := congrArg (· % G.fst) h
          simpa [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt,
            Nat.mod_eq_of_lt p₂.2.isLt] using this
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_range] at hidx
        let u : Fin G.fst := ⟨idx / G.fst, Nat.div_lt_of_lt_mul hidx.1⟩
        let v : Fin G.fst := ⟨idx % G.fst, Nat.mod_lt idx hN⟩
        have heq : u.val * G.fst + v.val = idx := by
          dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod idx G.fst
        refine ⟨(u, v), ?_, heq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hbit := hidx.2; rw [← heq, encodeFinGraph_getD_entry] at hbit; simpa using hbit
    rw [hbij, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1; ext idx; simp

private lemma edgeCount2Flat_le_sq (G : SimpleGraph.FinGraph) :
    edgeCount2Flat G ≤ G.fst * G.fst :=
  (List.length_filter_le _ _).trans_eq (List.length_range)

/-! ### 6. Tardos's Theorem (1988) Under Standard Lean Axioms -/

/-- **Tardos's Theorem (1988)** — É. Tardos, *"The gap between monotone and non-monotone circuit
complexity is exponential"*, *Combinatorica* **8**(1) (1988), 141–142 (`doi:10.1007/BF02122563`),
proved unconditionally under standard Lean axioms via integer-grid projected subgradient descent on
`PaperLib.Circuit.phiTheta` with exact shifted integer matrix-power iteration.

There exists a decision problem `T ⊆ CliqueInstance` in `InP encodeClique` that is monotone under
edge addition on any fixed vertex count `n`, accepts every instance `(G, k) ∈ cliqueLanguage`, and
rejects every instance `(G, k)` (`k ≥ 1`) whose graph is `(k - 1)`-colourable. -/
theorem tardos_monotone_clique_coloring_in_P :
    ∃ T : Set CliqueInstance,
      InP encodeClique T ∧
      (∀ (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)) (k : ℕ),
        G₁ ≤ G₂ → (⟨n, G₁⟩, k) ∈ T → (⟨n, G₂⟩, k) ∈ T) ∧
      (∀ I : CliqueInstance, I ∈ cliqueLanguage → I ∈ T) ∧
      (∀ (G : SimpleGraph.FinGraph) (k : ℕ), 1 ≤ k → G.snd.Colorable (k - 1) → (G, k) ∉ T) := by
  classical
  let T : Set CliqueInstance := {I | tardosDecider I = true}
  refine ⟨T, InP.of_bool_computableInPolyTime tardosDecider poly_tardosDecider, ?_, ?_, ?_⟩
  · intro n G₁ G₂ k hle hT₁
    by_cases hk0 : k = 0
    · simp [T, tardosDecider, hk0]
    by_cases hNlt : n < k
    · simp [T, tardosDecider, hk0] at hT₁; omega
    have hNpos : 0 < n := by omega
    by_cases hEq : G₁ = G₂
    · subst hEq; exact hT₁
    simp only [T, Set.mem_ofPred_eq, tardosDecider, hk0, hNlt, ↓reduceIte, decide_eq_true_eq]
      at hT₁ ⊢
    set F₁ : SimpleGraph.FinGraph := ⟨n, G₁⟩
    set F₂ : SimpleGraph.FinGraph := ⟨n, G₂⟩
    have hcard_lt : edgeCount2Flat F₁ < edgeCount2Flat F₂ := by
      rw [edgeCount2Flat_eq_card, edgeCount2Flat_eq_card]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hfeq ↦ hEq ?_⟩)
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hle hp
      · ext u v; constructor
        · exact fun h ↦ hle h
        · intro h
          have : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ G₁.Adj p.1 p.2) := by
            rw [hfeq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
          simpa using this
    have happrox1 := abs_le.mp (runSubgradFlat_approx_phiTheta F₁ hNpos)
    have happrox2 := abs_le.mp (runSubgradFlat_approx_phiTheta F₂ hNpos)
    have hphi_le : phiTheta hNpos G₁ ≤ phiTheta hNpos G₂ := phiTheta_mono hNpos hle
    have hMpos : (0 : ℝ) < (tardosMod n : ℝ) := Nat.cast_pos.mpr (tardosMod_pos n)
    have hQpos : (0 : ℝ) < (subgradParamQ n : ℝ) := Nat.cast_pos.mpr (subgradParamQ_pos hNpos)
    have he2_step : (edgeCount2Flat F₁ : ℝ) + 1 ≤ (edgeCount2Flat F₂ : ℝ) := by
      exact_mod_cast hcard_lt
    set b₁ := natCodeToInt ((runSubgradFlat F₁).getD 0 0)
    set b₂ := natCodeToInt ((runSubgradFlat F₂).getD 0 0)
    have hdiff : (b₁ : ℝ) / (subgradParamQ n : ℝ) +
          (edgeCount2Flat F₁ : ℝ) / (2 * (tardosMod n : ℝ)) ≤
        (b₂ : ℝ) / (subgradParamQ n : ℝ) + (edgeCount2Flat F₂ : ℝ) / (2 * (tardosMod n : ℝ)) := by
      have h1 : (1 : ℝ) / (2 * (tardosMod n : ℝ)) = 4 * (1 / (8 * (tardosMod n : ℝ))) := by
        field_simp [hMpos.ne']; ring
      have h2 : (edgeCount2Flat F₁ : ℝ) / (2 * (tardosMod n : ℝ)) +
          1 / (2 * (tardosMod n : ℝ)) ≤ (edgeCount2Flat F₂ : ℝ) / (2 * (tardosMod n : ℝ)) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right he2_step (by positivity)
      have : (0 : ℝ) < 1 / (8 * (tardosMod n : ℝ)) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff
      (by positivity : (0 : ℝ) ≤ 4 * (subgradParamQ n : ℝ) * (tardosMod n : ℝ))
    have hL : 4 * (subgradParamQ n : ℝ) * (tardosMod n : ℝ) *
        ((b₁ : ℝ) / (subgradParamQ n : ℝ) + (edgeCount2Flat F₁ : ℝ) / (2 * (tardosMod n : ℝ))) =
        4 * (tardosMod n : ℝ) * (b₁ : ℝ) + 2 * (subgradParamQ n : ℝ) * (edgeCount2Flat F₁ : ℝ) := by
      field_simp [hQpos.ne', hMpos.ne']; ring
    have hR : 4 * (subgradParamQ n : ℝ) * (tardosMod n : ℝ) *
        ((b₂ : ℝ) / (subgradParamQ n : ℝ) + (edgeCount2Flat F₂ : ℝ) / (2 * (tardosMod n : ℝ))) =
        4 * (tardosMod n : ℝ) * (b₂ : ℝ) + 2 * (subgradParamQ n : ℝ) * (edgeCount2Flat F₂ : ℝ) := by
      field_simp [hQpos.ne', hMpos.ne']; ring
    rw [hL, hR] at hmul
    have hT1_r : (4 * (k : ℝ) - 1) * (subgradParamQ n : ℝ) * (tardosMod n : ℝ) ≤
        4 * (tardosMod n : ℝ) * (b₁ : ℝ) + 2 * (subgradParamQ n : ℝ) * (edgeCount2Flat F₁ : ℝ) := by
      have hr : (((4 * (k : ℤ) - 1) * (subgradParamQ n : ℤ) * (tardosMod n : ℤ) : ℤ) : ℝ) ≤
          (((4 * (tardosMod n : ℤ)) * b₁ + (2 * (subgradParamQ n : ℤ)) * (edgeCount2Flat F₁ : ℤ) :
            ℤ) : ℝ) := by exact_mod_cast hT₁
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using hr
    have hT2_z : (((4 * (k : ℤ) - 1) * (subgradParamQ n : ℤ) * (tardosMod n : ℤ) : ℤ) : ℝ) ≤
        (((4 * (tardosMod n : ℤ)) * b₂ + (2 * (subgradParamQ n : ℤ)) * (edgeCount2Flat F₂ : ℤ) :
          ℤ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using hT1_r.trans hmul
    exact_mod_cast hT2_z
  · rintro ⟨G, k⟩ hC
    by_cases hk0 : k = 0
    · simp [T, tardosDecider, hk0]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨S, hS⟩ := hC; dsimp only at hS
    have hk_le_N : k ≤ G.fst := by
      rw [← hS.card_eq]; exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin G.fst)
    have hNpos : 0 < G.fst := lt_of_lt_of_le hk1 hk_le_N
    have hN_nlt : ¬ G.fst < k := by omega
    simp only [T, Set.mem_ofPred_eq, tardosDecider, hk0, hN_nlt, ↓reduceIte, decide_eq_true_eq]
    set N := G.fst; set b := natCodeToInt ((runSubgradFlat G).getD 0 0)
    have hphi_ge : (k : ℝ) ≤ phiTheta hNpos G.snd := le_phiTheta_of_isNClique hNpos hk1 hS
    have happrox := (abs_le.mp (runSubgradFlat_approx_phiTheta G hNpos)).1
    have hMpos : (0 : ℝ) < (tardosMod N : ℝ) := Nat.cast_pos.mpr (tardosMod_pos N)
    have hQpos : (0 : ℝ) < (subgradParamQ N : ℝ) := Nat.cast_pos.mpr (subgradParamQ_pos hNpos)
    have hMge2 : (2 : ℝ) ≤ (tardosMod N : ℝ) := by
      have : 2 ≤ tardosMod N := by
        have := Nat.mul_pos hNpos hNpos; change 2 ≤ N * N + 1; omega
      exact_mod_cast this
    have h18_le : 1 / (8 * (tardosMod N : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have he2_nn : (0 : ℝ) ≤ (edgeCount2Flat G : ℝ) / (2 * (tardosMod N : ℝ)) := by positivity
    have hval : (k : ℝ) - 1 / 4 ≤
        (b : ℝ) / (subgradParamQ N : ℝ) + (edgeCount2Flat G : ℝ) / (2 * (tardosMod N : ℝ)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hval
      (by positivity : (0 : ℝ) ≤ 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ))
    have hL : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) * ((k : ℝ) - 1 / 4) =
        (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) := by ring
    have hR : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) *
        ((b : ℝ) / (subgradParamQ N : ℝ) + (edgeCount2Flat G : ℝ) / (2 * (tardosMod N : ℝ))) =
        4 * (tardosMod N : ℝ) * (b : ℝ) + 2 * (subgradParamQ N : ℝ) * (edgeCount2Flat G : ℝ) := by
      field_simp [hQpos.ne', hMpos.ne']; ring
    rw [hL, hR] at hmul
    have hr : (((4 * (k : ℤ) - 1) * (subgradParamQ N : ℤ) * (tardosMod N : ℤ) : ℤ) : ℝ) ≤
        (((4 * (tardosMod N : ℤ)) * b + (2 * (subgradParamQ N : ℤ)) * (edgeCount2Flat G : ℤ) :
          ℤ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using hmul
    exact_mod_cast hr
  · intro G k hk1 hcol hT
    have hk0 : k ≠ 0 := by omega
    by_cases hNlt : G.fst < k
    · simp [T, tardosDecider, hk0] at hT; omega
    have hNpos : 0 < G.fst := by omega
    simp only [T, Set.mem_ofPred_eq, tardosDecider, hk0, hNlt, ↓reduceIte, decide_eq_true_eq] at hT
    set N := G.fst; set b := natCodeToInt ((runSubgradFlat G).getD 0 0)
    by_cases hk_eq1 : k = 1
    · subst hk_eq1; obtain ⟨χ⟩ := hcol; exact Fin.elim0 (χ ⟨0, hNpos⟩)
    have hphi_le : phiTheta hNpos G.snd ≤ ((k - 1 : ℕ) : ℝ) :=
      phiTheta_le_of_colorable hNpos (by omega) (by omega) hcol
    have happrox := (abs_le.mp (runSubgradFlat_approx_phiTheta G hNpos)).2
    have hMpos : (0 : ℝ) < (tardosMod N : ℝ) := Nat.cast_pos.mpr (tardosMod_pos N)
    have hQpos : (0 : ℝ) < (subgradParamQ N : ℝ) := Nat.cast_pos.mpr (subgradParamQ_pos hNpos)
    have he2_le : (edgeCount2Flat G : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (edgeCount2Flat G : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast edgeCount2Flat_le_sq G
      linarith [sq (N : ℝ)]
    have hM_eq : (tardosMod N : ℝ) = (N : ℝ) ^ 2 + 1 := by
      change ((N * N + 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 + 1; push_cast; ring
    have hgap_lt : 1 / (8 * (tardosMod N : ℝ)) +
        (edgeCount2Flat G : ℝ) / (2 * (tardosMod N : ℝ)) < 3 / 4 := by
      have h1 : 1 / (8 * (tardosMod N : ℝ)) + (edgeCount2Flat G : ℝ) / (2 * (tardosMod N : ℝ)) =
          (1 + 4 * (edgeCount2Flat G : ℝ)) / (8 * (tardosMod N : ℝ)) := by
        field_simp [hMpos.ne']; ring
      rw [h1, div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg (N : ℝ)]
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    have hval_lt : (b : ℝ) / (subgradParamQ N : ℝ) +
        (edgeCount2Flat G : ℝ) / (2 * (tardosMod N : ℝ)) < (k : ℝ) - 1 / 4 := by linarith
    have hmul := mul_lt_mul_of_pos_left hval_lt
      (by positivity : (0 : ℝ) < 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ))
    have hL : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) *
        ((b : ℝ) / (subgradParamQ N : ℝ) + (edgeCount2Flat G : ℝ) / (2 * (tardosMod N : ℝ))) =
        4 * (tardosMod N : ℝ) * (b : ℝ) + 2 * (subgradParamQ N : ℝ) * (edgeCount2Flat G : ℝ) := by
      field_simp [hQpos.ne', hMpos.ne']; ring
    have hR : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) * ((k : ℝ) - 1 / 4) =
        (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) := by ring
    rw [hL, hR] at hmul
    have hT_r : (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) ≤
        4 * (tardosMod N : ℝ) * (b : ℝ) + 2 * (subgradParamQ N : ℝ) * (edgeCount2Flat G : ℝ) := by
      have hr : (((4 * (k : ℤ) - 1) * (subgradParamQ N : ℤ) * (tardosMod N : ℤ) : ℤ) : ℝ) ≤
          (((4 * (tardosMod N : ℤ)) * b + (2 * (subgradParamQ N : ℤ)) * (edgeCount2Flat G : ℤ) :
            ℤ) : ℝ) := by exact_mod_cast hT
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using hr
    linarith

end PaperLib.Circuit
