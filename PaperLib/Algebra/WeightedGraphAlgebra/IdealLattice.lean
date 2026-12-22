module

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import PaperLib.RingTheory.TwoSidedIdeal.Mul

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Ideal Lattice Distributivity and Commutativity for Leavitt Path Algebras

This module proves Rangaswamy (2017) Theorems 3.4 and 4.3 for row-finite unweighted Leavitt path
algebras `Quiver.RowFiniteLeavittPathAlgebra K V` over a field `K`:

1. **Ideal lattice distributivity for PIDs and Laurent polynomials**:
   Every principal ideal domain has a distributive ideal lattice
   (`isDistribLattice_ideal_of_isPrincipalIdealRing`), and `LaurentPolynomial K` is a PID
   (`isPrincipalIdealRing_laurentPolynomial`, via `IsLocalization.isPrincipalIdealRing`),
   yielding `isDistribLattice_ideal_laurentPolynomial`.
2. **Vertex traces (`vertexTrace`, `vertexTraceHS`)**:
   Every two-sided ideal `I` of `RowFiniteLeavittPathAlgebra k V` over a commutative ring `k` has a
   hereditary saturated vertex trace `vertexTrace I = {u : V | vertex u ∈ I}` satisfying
   `vertexIdeal k (vertexTrace I) ≤ I`, `vertexTrace (I ⊓ J) = vertexTrace I ∩ vertexTrace J`,
   `vertexIdeal k (vertexTrace I ∩ vertexTrace J) ≤ I * J`, and the vertex-trace distributive law
   `vertexTrace (I ⊓ (J ⊔ L)) = vertexTrace ((I ⊓ J) ⊔ (I ⊓ L))`.
3. **Vertex-free ideals lie in `noExitCycleIdeal`**:
   Over a field `K` and row-finite quiver `V`, any two-sided ideal containing no vertices lies in
   `noExitCycleIdeal K V` (`le_noExitCycleIdeal_of_forall_vertex_notMem`); consequently the image
   of any ideal `I` under `hereditaryQuotientHom K (vertexTraceHS I)` lies in `noExitCycleIdeal`.
4. **Cycle ideals and Laurent matrix-entry extraction**:
   For each no-exit cycle class `γ : NoExitCycleClass V`,
   `cycleIdeal I γ : Ideal (LaurentPolynomial K)` records all Laurent polynomials `f` with
   `evalLaurent γ f ∈ I`. When `γ.baseVertex ∉ vertexTrace I`, every matrix entry of
   `noExitCycleRep K γ x` for `x ∈ I` lies in `cycleIdeal I γ`.
5. **Main theorems (Rangaswamy 2017, Theorems 3.4 & 4.3)**:
   * `Quiver.RowFiniteLeavittPathAlgebra.twoSidedIdeal_mul_comm`:
     `I * J = J * I` for all two-sided ideals `I, J` of `RowFiniteLeavittPathAlgebra K V`.
   * `Quiver.RowFiniteLeavittPathAlgebra.isDistribLattice_twoSidedIdeal`:
     `IsDistribLattice (TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V))`.
6. **Concrete `[Nontrivial]` witnesses**:
   Explicit instantiations on `WeightedRoseQuiver 1` and `DisjointTwoLoopsQuiver` over `ℚ`.

## Main declarations

* `isDistribLattice_ideal_of_isPrincipalIdealRing`,
  `isPrincipalIdealRing_laurentPolynomial`,
  `isDistribLattice_ideal_laurentPolynomial`.
* `Quiver.RowFiniteLeavittPathAlgebra.vertexTrace`,
  `Quiver.RowFiniteLeavittPathAlgebra.vertexTraceHS`,
  `Quiver.RowFiniteLeavittPathAlgebra.vertexIdeal_vertexTrace_le`,
  `Quiver.RowFiniteLeavittPathAlgebra.vertexTrace_inf`,
  `Quiver.RowFiniteLeavittPathAlgebra.vertexIdeal_inter_le_mul`,
  `Quiver.RowFiniteLeavittPathAlgebra.vertexTrace_inf_sup`.
* `Quiver.RowFiniteLeavittPathAlgebra.le_noExitCycleIdeal_of_forall_vertex_notMem`,
  `Quiver.RowFiniteLeavittPathAlgebra.ker_hereditaryQuotientHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.map_hereditaryQuotientHom_vertexTraceHS_le_noExitCycleIdeal`.
* `Quiver.RowFiniteLeavittPathAlgebra.cycleIdeal`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleRep_smul_laurent`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleRep_mul_entry`,
  `Quiver.RowFiniteLeavittPathAlgebra.evalLaurent_entry_mem_of_matrixHom_mem`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleRep_entry_mem_cycleIdeal`.
* `Quiver.RowFiniteLeavittPathAlgebra.twoSidedIdeal_mul_comm`,
  `Quiver.RowFiniteLeavittPathAlgebra.isDistribLattice_twoSidedIdeal`.
-/

@[expose] public section

universe u v w

open PaperLib (IsDistribLattice)

/-! ### 1. Ideal Lattice Distributivity for Principal Ideal Domains and Laurent Polynomials -/

section PIDDistributivity

/-- Every principal ideal domain has a distributive lattice of ideals. -/
theorem isDistribLattice_ideal_of_isPrincipalIdealRing {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : IsDistribLattice (Ideal R) := by
  refine IsDistribLattice.of_inf_sup_le fun A B C x hx ↦ ?_
  obtain ⟨hxA, hxBC⟩ := Submodule.mem_inf.mp hx
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hxBC
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (Ideal.span ({b, c} : Set R))
  have hd' : Ideal.span ({b, c} : Set R) = Ideal.span ({d} : Set R) := hd
  have hb_mem : b ∈ Ideal.span ({d} : Set R) := hd' ▸ Ideal.subset_span (Set.mem_insert b {c})
  have hc_mem : c ∈ Ideal.span ({d} : Set R) :=
    hd' ▸ Ideal.subset_span (Set.mem_insert_of_mem b rfl)
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.mp hb_mem
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.mp hc_mem
  have hd_mem : d ∈ Ideal.span ({b, c} : Set R) := by
    rw [hd']; exact Ideal.subset_span rfl
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hd_mem
  by_cases hd0 : d = 0
  · rw [hd0, zero_mul] at hb' hc'
    rw [hb', hc', add_zero]
    exact Submodule.zero_mem _
  · have h1 : u * b' + v * c' = 1 := by
      apply mul_left_cancel₀ hd0
      calc d * (u * b' + v * c')
          = u * (d * b') + v * (d * c') := by ring
        _ = u * b + v * c := by rw [← hb', ← hc']
        _ = d := huv
        _ = d * 1 := (mul_one d).symm
    have hsplit : b + c = (b + c) * (u * b') + (b + c) * (v * c') := by
      rw [← mul_add, h1, mul_one]
    have h1_mem : (b + c) * (u * b') ∈ A ⊓ B := by
      refine Submodule.mem_inf.mpr ⟨A.mul_mem_right _ hxA, ?_⟩
      have heq : (b + c) * (u * b') = (u * (b' + c')) * b := by
        rw [hb', hc']; ring
      rw [heq]
      exact B.mul_mem_left _ hb
    have h2_mem : (b + c) * (v * c') ∈ A ⊓ C := by
      refine Submodule.mem_inf.mpr ⟨A.mul_mem_right _ hxA, ?_⟩
      have heq : (b + c) * (v * c') = (v * (b' + c')) * c := by
        rw [hb', hc']; ring
      rw [heq]
      exact C.mul_mem_left _ hc
    rw [hsplit]
    exact Submodule.add_mem_sup h1_mem h2_mem

/-- The Laurent polynomial ring `LaurentPolynomial K` over a field `K` is a principal ideal ring. -/
theorem isPrincipalIdealRing_laurentPolynomial (K : Type w) [Field K] :
    IsPrincipalIdealRing (LaurentPolynomial K) :=
  IsLocalization.isPrincipalIdealRing (Submonoid.powers (Polynomial.X : Polynomial K))
    (LaurentPolynomial K)

/-- The lattice of ideals of `LaurentPolynomial K` over a field `K` is distributive. -/
theorem isDistribLattice_ideal_laurentPolynomial (K : Type w) [Field K] :
    IsDistribLattice (Ideal (LaurentPolynomial K)) :=
  have _ : IsPrincipalIdealRing (LaurentPolynomial K) :=
    isPrincipalIdealRing_laurentPolynomial K
  isDistribLattice_ideal_of_isPrincipalIdealRing

end PIDDistributivity

namespace Quiver

namespace RowFiniteLeavittPathAlgebra

/-! ### 2. Vertex Traces of Two-Sided Ideals -/

section VertexTrace

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

/-- The vertex trace `I ∩ V = {u : V | vertex u ∈ I}` of a two-sided ideal `I` of
`RowFiniteLeavittPathAlgebra k V`. -/
def vertexTrace (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) : Set V :=
  {u : V | vertex (k := k) u ∈ I}

/-- Definitional unfolding of `vertexTrace`. -/
theorem vertexTrace_def (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    vertexTrace I = {u : V | vertex (k := k) u ∈ I} := rfl

@[simp, grind =] theorem mem_vertexTrace_iff
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)} {u : V} :
    u ∈ vertexTrace I ↔ vertex (k := k) u ∈ I := Iff.rfl

/-- `vertexTrace` is monotone with respect to ideal inclusion. -/
theorem vertexTrace_mono {I J : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)} (h : I ≤ J) :
    vertexTrace I ⊆ vertexTrace J := fun _ hu ↦ h hu

/-- The vertex trace of any two-sided ideal is a hereditary vertex set. -/
theorem isHereditarySet_vertexTrace (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    IsHereditarySet (vertexTrace I) := by
  rintro u v hu ⟨e⟩
  rw [mem_vertexTrace_iff] at hu ⊢
  have heq : vertex (k := k) v = ghost e * vertex u * arrow e := by
    rw [ghost_mul_vertex, ghost_mul_arrow_self]
  rw [heq]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hu)

/-- The vertex trace of any two-sided ideal is a saturated vertex set. -/
theorem isSaturatedSet_vertexTrace (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    IsSaturatedSet (vertexTrace I) := by
  classical
  intro u hu hall
  rw [mem_vertexTrace_iff, ← sum_arrow_mul_ghost (k := k) hu]
  refine TwoSidedIdeal.finsetSum_mem I _ _ fun s _ ↦ ?_
  rw [← arrow_mul_vertex s.2, mul_assoc]
  exact I.mul_mem_left _ _ (I.mul_mem_right _ _ (hall s))

/-- The vertex trace of a two-sided ideal bundled as a `HereditarySaturatedSet V`. -/
def vertexTraceHS (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    HereditarySaturatedSet V :=
  HereditarySaturatedSet.ofSet (vertexTrace I)
    ⟨isHereditarySet_vertexTrace I, isSaturatedSet_vertexTrace I⟩

/-- Definitional unfolding of `vertexTraceHS`. -/
theorem vertexTraceHS_def (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    vertexTraceHS I = HereditarySaturatedSet.ofSet (vertexTrace I)
      ⟨isHereditarySet_vertexTrace I, isSaturatedSet_vertexTrace I⟩ := rfl

@[simp, norm_cast] theorem coe_vertexTraceHS
    (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    (vertexTraceHS I : Set V) = vertexTrace I := rfl

@[simp, grind =] theorem mem_vertexTraceHS_iff
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)} {u : V} :
    u ∈ vertexTraceHS I ↔ vertex (k := k) u ∈ I := Iff.rfl

/-- Every two-sided ideal contains the ideal generated by its vertex trace. -/
theorem vertexIdeal_vertexTrace_le (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    vertexIdeal k (vertexTrace I) ≤ I := by
  rw [vertexIdeal_def, TwoSidedIdeal.span_le]
  rintro _ ⟨u, hu, rfl⟩
  exact hu

/-- `vertexTrace` preserves binary intersections. -/
@[simp, grind =] theorem vertexTrace_inf
    (I J : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    vertexTrace (I ⊓ J) = vertexTrace I ∩ vertexTrace J := by
  ext u; simp [mem_vertexTrace_iff, TwoSidedIdeal.mem_inf]

/-- The ideal generated by `vertexTrace I ∩ vertexTrace J` is contained in `I * J`. -/
theorem vertexIdeal_inter_le_mul (I J : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    vertexIdeal k (vertexTrace I ∩ vertexTrace J) ≤ I * J := by
  rw [vertexIdeal_def, TwoSidedIdeal.span_le]
  rintro _ ⟨u, ⟨huI, huJ⟩, rfl⟩
  rw [← vertex_mul_self (k := k) u]
  exact TwoSidedIdeal.mul_mem_mul huI huJ

/-- Distributivity of `vertexTrace` for binary meet over join:
`vertexTrace (I ⊓ (J ⊔ L)) = vertexTrace ((I ⊓ J) ⊔ (I ⊓ L))`. -/
theorem vertexTrace_inf_sup (I J L : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) :
    vertexTrace (I ⊓ (J ⊔ L)) = vertexTrace ((I ⊓ J) ⊔ (I ⊓ L)) := by
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨hvI, hvJL⟩ := (TwoSidedIdeal.mem_inf _).mp hv
    obtain ⟨y, hyJ, z, hzL, hyz⟩ := TwoSidedIdeal.mem_sup.mp hvJL
    have hmul : vertex (k := k) v = vertex v * y + vertex v * z := by
      rw [← mul_add, hyz, vertex_mul_self]
    rw [mem_vertexTrace_iff, hmul]
    exact TwoSidedIdeal.mem_sup.mpr
      ⟨vertex v * y,
        (TwoSidedIdeal.mem_inf _).mpr ⟨I.mul_mem_right _ _ hvI, J.mul_mem_left _ _ hyJ⟩,
       vertex v * z,
        (TwoSidedIdeal.mem_inf _).mpr ⟨I.mul_mem_right _ _ hvI, L.mul_mem_left _ _ hzL⟩,
       rfl⟩
  · exact vertexTrace_mono (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))

end VertexTrace

/-! ### 3. Vertex-Free Ideals Lie in `noExitCycleIdeal` -/

section VertexFreeIdeals

private theorem exists_path_length_or_sink' {W : Type*} [Quiver W] (v : W) :
    ∀ n : ℕ, ∃ (w : W) (p : Path v w), p.length = n ∨ TauCeti.Quiver.IsSink w
  | 0 => ⟨v, Path.nil, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨w, p, hlen | hsink⟩ := exists_path_length_or_sink' v n
    · by_cases hs : TauCeti.Quiver.IsSink w
      · exact ⟨w, p, Or.inr hs⟩
      · obtain ⟨⟨w', e⟩⟩ := not_isSink_iff_nonempty_star.mp hs
        exact ⟨w', p.cons e, Or.inl (by rw [Path.length_cons, hlen])⟩
    · exact ⟨w, p, Or.inr hsink⟩

private theorem mapPath_cyclePowNat' {V : Type u} [Quiver.{v} V] {H : Set V}
    {v : HereditaryCompl H} (c : Path v v) (m : ℕ) :
    (HereditaryCompl.incl H).mapPath (c.cyclePowNat m) =
      ((HereditaryCompl.incl H).mapPath c).cyclePowNat m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Path.cyclePowNat_succ, Path.cyclePowNat_succ, Prefunctor.mapPath_comp, ih]

/-- In the Leavitt path algebra of a row-finite quiver `V` over a field `K`, every two-sided ideal
containing no vertex idempotents `vertex u` is contained in `noExitCycleIdeal K V`. -/
theorem le_noExitCycleIdeal_of_forall_vertex_notMem
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V)
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V)}
    (hno : ∀ u : V, vertex (k := K) u ∉ I) :
    I ≤ noExitCycleIdeal K V := by
  let H : HereditarySaturatedSet V := hereditarySaturatedClosure (noExitCycleVertices V)
  have hIeq : vertexIdeal K (H : Set V) = noExitCycleIdeal K V := by
    rw [vertexIdeal_hereditarySaturatedClosure_eq K isHereditarySet_noExitCycleVertices]
    rfl
  intro x hxI
  by_contra hxnot
  have hπx : hereditaryQuotientHom K H x ≠ 0 := fun h0 ↦
    hxnot (hIeq ▸ (hereditaryQuotientHom_eq_zero_iff K hrow H).mp h0)
  obtain ⟨a', b', hred⟩ := reduction_theorem (hrow.hereditaryCompl (H : Set V)) hπx
  obtain ⟨a, rfl⟩ := hereditaryQuotientHom_surjective K H a'
  obtain ⟨b, rfl⟩ := hereditaryQuotientHom_surjective K H b'
  let y : RowFiniteLeavittPathAlgebra K V := a * x * b
  have hyI : y ∈ I := I.mul_mem_right _ b (I.mul_mem_left a _ hxI)
  have hπy : hereditaryQuotientHom K H a * hereditaryQuotientHom K H x *
      hereditaryQuotientHom K H b = hereditaryQuotientHom K H y := by
    simp only [y, map_mul]
  rw [hπy] at hred
  rcases hred with ⟨v', hv'⟩ | ⟨v', c', s, coeff, hc', h0s, hcoeff0, hsum⟩
  · let z : RowFiniteLeavittPathAlgebra K V := y - vertex v'.val
    have hz : z ∈ noExitCycleIdeal K V := by
      rw [← hIeq, ← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, hv',
        hereditaryQuotientHom_vertex_of_notMem K H v'.notMem, sub_self]
    obtain ⟨N, hN⟩ := exists_ghostPath_mul_eq_zero_of_mem_noExitCycleIdeal hz
    obtain ⟨w', α', hα'⟩ := exists_path_length_or_sink' v' N
    let α : Path v'.val w'.val := (HereditaryCompl.incl (H : Set V)).mapPath α'
    have hα_not : ∀ u ∈ α.vertices, u ∉ noExitCycleVertices V := fun u hu hmem ↦
      HereditaryCompl.mapPath_vertex_notMem α' hu (subset_hereditarySaturatedClosure _ hmem)
    have hα_cond : N ≤ α.length ∨ TauCeti.Quiver.IsSink w'.val := by
      rcases hα' with hlen | hsink
      · left
        have hlen' : α.length = α'.length := HereditaryCompl.length_mapPath α'
        omega
      · right
        exact (isSink_hereditaryCompl_iff hrow H.isSaturatedSet w').mp hsink
    have hkill : ghostPath (k := K) α * z = 0 := hN α hα_not hα_cond
    have hw_eq : ghostPath (k := K) α * y * realPath α = vertex w'.val := by
      have hyz : y = z + vertex v'.val := (sub_add_cancel y _).symm
      rw [hyz, mul_add, hkill, zero_add, ghostPath_mul_vertex, ghostPath_mul_realPath_self]
    have hwI : vertex (k := K) w'.val ∈ I :=
      hw_eq ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hyI)
    exact hno w'.val hwI
  · let c : Path v'.val v'.val := (HereditaryCompl.incl (H : Set V)).mapPath c'
    have hc_cyc : c.IsCycle := HereditaryCompl.isCycle_mapPath hc'.isCycle
    let p_sum : RowFiniteLeavittPathAlgebra K V :=
      ∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)
    have hπp : hereditaryQuotientHom K H p_sum =
        ∑ m ∈ s, coeff m • realPath (c'.cyclePowNat m) := by
      simp only [p_sum, map_sum, map_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      have hmp : (HereditaryCompl.incl (H : Set V)).mapPath (c'.cyclePowNat m) =
          c.cyclePowNat m := mapPath_cyclePowNat' c' m
      rw [← hmp]
      exact hereditaryQuotientHom_realPath_mapPath K H (c'.cyclePowNat m)
    let z : RowFiniteLeavittPathAlgebra K V := y - p_sum
    have hz : z ∈ noExitCycleIdeal K V := by
      rw [← hIeq, ← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, hsum, hπp, sub_self]
    obtain ⟨N, hN⟩ := exists_ghostPath_mul_eq_zero_of_mem_noExitCycleIdeal hz
    have hc_exit : c.HasExit := by
      by_contra hno_exit
      have hv_mem : v'.val ∈ noExitCycleVertices V :=
        mem_noExitCycleVertices_iff_exists_based.mpr ⟨c, ⟨hc_cyc, hno_exit⟩⟩
      exact v'.notMem (subset_hereditarySaturatedClosure _ hv_mem)
    obtain ⟨a₀, b₀, w₂, c₁, e, c₂, f, hc_eq, hfe⟩ := Path.hasExit_iff.mp hc_exit
    let γ_path : Path v'.val a₀ := (c.cyclePowNat N).comp c₁
    let δ : Path v'.val w₂ := γ_path.cons f
    have hc_not : ∀ u ∈ c.vertices, u ∉ noExitCycleVertices V := fun u hu hmem ↦
      HereditaryCompl.mapPath_vertex_notMem c' hu (subset_hereditarySaturatedClosure _ hmem)
    have hpow_not : ∀ n, ∀ u ∈ (c.cyclePowNat n).vertices, u ∉ noExitCycleVertices V := by
      intro n
      induction n with
      | zero =>
        intro u hu
        simp only [Path.cyclePowNat_zero, Path.vertices_nil, List.mem_singleton] at hu
        exact hu ▸ hc_not v'.val (Path.start_mem_vertices c)
      | succ n ih =>
        intro u hu
        rw [Path.cyclePowNat_succ, Path.vertices_comp, List.mem_append] at hu
        rcases hu with h1 | h2
        · exact ih u (List.mem_of_mem_dropLast h1)
        · exact hc_not u h2
    have hγ_not : ∀ u ∈ γ_path.vertices, u ∉ noExitCycleVertices V := by
      intro u hu
      rw [Path.vertices_comp, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hpow_not N u (List.mem_of_mem_dropLast h1)
      · apply hc_not u
        rw [hc_eq, Path.vertices_comp, List.mem_append]
        left
        have hdrop : (c₁.cons e).vertices.dropLast = c₁.vertices := by
          rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
        rw [hdrop]; exact h2
    have hγ_len : N ≤ γ_path.length := by
      have hclen : 1 ≤ c.length := hc_cyc.1
      have hpow_len : ∀ n, (c.cyclePowNat n).length = n * c.length := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Path.cyclePowNat_succ, Path.length_comp, ih, Nat.succ_mul]
      rw [Path.length_comp, hpow_len]
      nlinarith
    have hkill_z : ghostPath (k := K) δ * z = 0 := by
      rw [ghostPath_cons, mul_assoc, hN γ_path hγ_not (Or.inl hγ_len), mul_zero]
    have hkill_pos : ∀ m : ℕ, 0 < m →
        ghostPath (k := K) δ * realPath (c.cyclePowNat m) * realPath δ = 0 := by
      intro m hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      have hcomm : (c.cyclePowNat (m' + 1)).comp (c.cyclePowNat N) =
          (c.cyclePowNat N).comp (c.cyclePowNat (m' + 1)) := by
        rw [← Path.cyclePowNat_add, ← Path.cyclePowNat_add, Nat.add_comm]
      have hpow1 : c.cyclePowNat (m' + 1) = c.comp (c.cyclePowNat m') := by
        rw [Nat.add_comm m' 1, Path.cyclePowNat_add,
          show c.cyclePowNat 1 = c by rw [Path.cyclePowNat_succ, Path.cyclePowNat_zero,
            Path.nil_comp]]
      have hcomp : (c.cyclePowNat (m' + 1)).comp δ =
          ((c.cyclePowNat N).comp (((c₁.cons e).comp c₂).comp
            ((c.cyclePowNat m').comp c₁))).cons f := by
        calc (c.cyclePowNat (m' + 1)).comp δ
            = (((c.cyclePowNat (m' + 1)).comp (c.cyclePowNat N)).comp c₁).cons f := by
              simp only [δ, γ_path, Path.comp_cons, Path.comp_assoc]
          _ = (((c.cyclePowNat N).comp (c.cyclePowNat (m' + 1))).comp c₁).cons f := by rw [hcomm]
          _ = ((c.cyclePowNat N).comp (c.comp ((c.cyclePowNat m').comp c₁))).cons f := by
              rw [hpow1]; simp only [Path.comp_assoc]
          _ = ((c.cyclePowNat N).comp (((c₁.cons e).comp c₂).comp
                ((c.cyclePowNat m').comp c₁))).cons f := by
              exact congrArg (fun p ↦ ((c.cyclePowNat N).comp
                (p.comp ((c.cyclePowNat m').comp c₁))).cons f) hc_eq
      have hstep : ghostPath (k := K) δ * (realPath (c.cyclePowNat (m' + 1)) * realPath δ) = 0 := by
        rw [← realPath_comp, hcomp, ghostPath_cons, realPath_cons, ghostPath_comp, realPath_comp,
          realPath_comp, realPath_comp, realPath_cons]
        simp only [mul_assoc]
        rw [← mul_assoc (ghostPath (c.cyclePowNat N)), ghostPath_mul_realPath_self,
          ← mul_assoc (vertex v'.val), vertex_mul_realPath,
          ← mul_assoc (ghostPath c₁), ghostPath_mul_realPath_self,
          ← mul_assoc (vertex a₀), vertex_mul_arrow,
          ← mul_assoc (ghost f), ghost_mul_arrow_of_ne (x := ⟨w₂, f⟩) (y := ⟨b₀, e⟩) hfe, zero_mul]
      rw [mul_assoc, hstep]
    have hconj : ghostPath (k := K) δ * y * realPath δ = coeff 0 • vertex w₂ := by
      have hyz : y = z + p_sum := (sub_add_cancel y _).symm
      rw [hyz, mul_add, hkill_z, zero_add]
      change ghostPath (k := K) δ * (∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)) * realPath δ = _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single 0]
      · rw [mul_smul_comm, smul_mul_assoc, Path.cyclePowNat_zero, realPath_nil,
          ghostPath_mul_vertex, ghostPath_mul_realPath_self]
      · intro m _ hm0
        rw [mul_smul_comm, smul_mul_assoc, hkill_pos m (Nat.pos_of_ne_zero hm0), smul_zero]
      · intro hnot; exact False.elim (hnot h0s)
    have hwI : vertex (k := K) w₂ ∈ I := by
      have hmem : coeff 0 • vertex (k := K) w₂ ∈ I :=
        hconj ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hyI)
      have h1 := smul_mem_twoSidedIdeal I (coeff 0)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hcoeff0, one_smul] at h1
    exact hno w₂ hwI

/-- The two-sided kernel of `hereditaryQuotientHom k H` is `vertexIdeal k (H : Set V)`. -/
theorem ker_hereditaryQuotientHom {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]
    (hrow : IsRowFinite V) (H : HereditarySaturatedSet V) :
    TwoSidedIdeal.ker (hereditaryQuotientHom k H) = vertexIdeal k (H : Set V) := by
  ext x
  rw [TwoSidedIdeal.mem_ker, hereditaryQuotientHom_eq_zero_iff k hrow H]

/-- Quotienting a two-sided ideal `I` by its vertex trace produces a vertex-free ideal, hence
contained in `noExitCycleIdeal`. -/
theorem map_hereditaryQuotientHom_vertexTraceHS_le_noExitCycleIdeal
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V)
    (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V)) :
    I.map (hereditaryQuotientHom K (vertexTraceHS I)) ≤
      noExitCycleIdeal K (HereditaryCompl (vertexTrace I)) := by
  refine le_noExitCycleIdeal_of_forall_vertex_notMem (hrow.hereditaryCompl _) fun u hu ↦ ?_
  rw [TwoSidedIdeal.mem_map_iff_of_surjective (hereditaryQuotientHom_surjective K _)] at hu
  obtain ⟨x, hxI, hx⟩ := hu
  have hsub : hereditaryQuotientHom K (vertexTraceHS I) (x - vertex u.val) = 0 := by
    rw [map_sub, hx, hereditaryQuotientHom_vertex_of_notMem K (vertexTraceHS I) u.notMem, sub_self]
  have hmem_ker : x - vertex u.val ∈ vertexIdeal K (vertexTrace I) :=
    (hereditaryQuotientHom_eq_zero_iff K hrow (vertexTraceHS I)).mp hsub
  have hvI : vertex (k := K) u.val ∈ I := by
    have hdiff := I.sub_mem hxI (vertexIdeal_vertexTrace_le I hmem_ker)
    rwa [sub_sub_cancel] at hdiff
  exact u.notMem hvI

end VertexFreeIdeals

/-! ### 4. Cycle Ideals and Representation Matrix Entries -/

section CycleIdeals

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

/-- The ideal of `LaurentPolynomial k` consisting of Laurent polynomials whose evaluation along
the base cycle of `γ` lies in `I`. -/
noncomputable def cycleIdeal (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V))
    (γ : NoExitCycleClass V) : Ideal (LaurentPolynomial k) where
  carrier := {f : LaurentPolynomial k | evalLaurent (k := k) γ f ∈ I}
  add_mem' hf hg := by
    change evalLaurent (k := k) γ (_ + _) ∈ I
    rw [evalLaurent_add]
    exact I.add_mem hf hg
  zero_mem' := by
    change evalLaurent (k := k) γ 0 ∈ I
    rw [evalLaurent_zero]
    exact I.zero_mem
  smul_mem' f g hg := by
    change evalLaurent (k := k) γ (f * g) ∈ I
    rw [evalLaurent_mul]
    exact I.mul_mem_left _ _ hg

/-- Definitional unfolding of `cycleIdeal`. -/
theorem cycleIdeal_def (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V))
    (γ : NoExitCycleClass V) :
    (cycleIdeal I γ : Set (LaurentPolynomial k)) = {f | evalLaurent (k := k) γ f ∈ I} := rfl

@[simp, grind =] theorem mem_cycleIdeal_iff
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)} {γ : NoExitCycleClass V}
    {f : LaurentPolynomial k} :
    f ∈ cycleIdeal I γ ↔ evalLaurent (k := k) γ f ∈ I := Iff.rfl

/-- Every operator `noExitCycleRep k γ x` is `LaurentPolynomial k`-linear. -/
theorem noExitCycleRep_smul_laurent (γ : NoExitCycleClass V) (x : RowFiniteLeavittPathAlgebra k V)
    (f : LaurentPolynomial k) (v : NoExitTargetPath γ →₀ LaurentPolynomial k) :
    noExitCycleRep k γ x (f • v) = f • noExitCycleRep k γ x v := by
  let S : NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) :=
    { carrier := {a | ∀ (g : LaurentPolynomial k) (w : NoExitTargetPath γ →₀ LaurentPolynomial k),
        noExitCycleRep k γ a (g • w) = g • noExitCycleRep k γ a w}
      zero_mem' := fun g w ↦ by simp
      add_mem' := fun ha hb g w ↦ by
        simp only [map_add, LinearMap.add_apply, ha g w, hb g w, smul_add]
      mul_mem' := fun ha hb g w ↦ by
        rw [map_mul]
        change noExitCycleRep k γ _ (noExitCycleRep k γ _ (g • w)) =
          g • noExitCycleRep k γ _ (noExitCycleRep k γ _ w)
        rw [hb g w, ha g _]
      smul_mem' := fun r _ ha g w ↦ by
        simp only [map_smul, LinearMap.smul_apply, ha g w, smul_comm r g] }
  let incl : S →ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hv_mem : ∀ u : V, vertex (k := k) u ∈ S := fun u g w ↦ by
    have h : noExitCycleRep k γ (vertex u) = (noExitCycleRepP k γ u).restrictScalars k :=
      lift_vertex ..
    rw [h]
    exact map_smul (noExitCycleRepP k γ u) g w
  have he_mem : ∀ ⦃a b : V⦄ (e : a ⟶ b), arrow (k := k) e ∈ S := fun _ _ e g w ↦ by
    have h : noExitCycleRep k γ (arrow e) = (noExitCycleRepS k γ e).restrictScalars k :=
      lift_arrow ..
    rw [h]
    exact map_smul (noExitCycleRepS k γ e) g w
  have hg_mem : ∀ ⦃a b : V⦄ (e : a ⟶ b), ghost (k := k) e ∈ S := fun _ _ e g w ↦ by
    have h : noExitCycleRep k γ (ghost e) = (noExitCycleRepT k γ e).restrictScalars k :=
      lift_ghost ..
    rw [h]
    exact map_smul (noExitCycleRepT k γ e) g w
  let sec : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] S :=
    lift (vp := fun u ↦ (⟨vertex u, hv_mem u⟩ : S))
      (ep := fun _ _ e ↦ ⟨arrow e, he_mem e⟩)
      (gp := fun _ _ e ↦ ⟨ghost e, hg_mem e⟩)
      (h_idem := fun u ↦ Subtype.ext (vertex_mul_self u))
      (h_orth := fun _ _ h ↦ Subtype.ext (vertex_mul_vertex_of_ne h))
      (h_ve := fun _ _ e ↦ Subtype.ext (vertex_mul_arrow e))
      (h_ev := fun _ _ e ↦ Subtype.ext (arrow_mul_vertex e))
      (h_vg := fun _ _ e ↦ Subtype.ext (vertex_mul_ghost e))
      (h_gv := fun _ _ e ↦ Subtype.ext (ghost_mul_vertex e))
      (h_ck1_diag := fun _ _ e ↦ Subtype.ext (ghost_mul_arrow_self e))
      (h_ck1_off := fun _ _ _ h ↦ Subtype.ext (ghost_mul_arrow_of_ne h))
      (h_ck2 := fun u hu ↦ Subtype.ext (by
        change incl (∑ s ∈ _, _) = vertex u
        rw [map_sum]; exact sum_arrow_mul_ghost hu))
  have hcomp : incl.comp sec = NonUnitalAlgHom.id k _ := by
    apply hom_ext
    · intro u; simp [incl, sec]
    · intro _ _ e; simp [incl, sec]
    · intro _ _ e; simp [incl, sec]
  have hx : (sec x).val = x := DFunLike.congr_fun hcomp x
  rw [← hx]
  exact (sec x).property f v

/-- Matrix multiplication formula for the `(p, q)` entry of `noExitCycleRep k γ (a * b)`. -/
theorem noExitCycleRep_mul_entry (γ : NoExitCycleClass V)
    (a b : RowFiniteLeavittPathAlgebra k V) (p q : NoExitTargetPath γ) :
    noExitCycleRep k γ (a * b) (Finsupp.single q 1) p =
      ∑ r ∈ (noExitCycleRep k γ b (Finsupp.single q 1)).support,
        noExitCycleRep k γ a (Finsupp.single r 1) p *
          noExitCycleRep k γ b (Finsupp.single q 1) r := by
  rw [map_mul]
  change noExitCycleRep k γ a (noExitCycleRep k γ b (Finsupp.single q 1)) p = _
  set w := noExitCycleRep k γ b (Finsupp.single q 1)
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  change (FunLike.evalAddMonoidHom (NoExitTargetPath γ →₀ LaurentPolynomial k) p)
      (∑ r ∈ w.support, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [FunLike.evalAddMonoidHom_apply]
  have hsm : Finsupp.single r (w r) = w r • Finsupp.single r (1 : LaurentPolynomial k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsm, noExitCycleRep_smul_laurent, smul_apply, smul_eq_mul, mul_comm]

/-- Helper: sandwiching a finitely supported matrix by two rank-one matrix units extracts a single
entry. -/
private theorem single_mul_matrix_mul_single {Λ : Type*} {S : Type*} [Ring S]
    (a b c d : Λ) (A : Matrix.FinSuppMatrix Λ S) :
    Matrix.FinSuppMatrix.single a b (1 : S) * A * Matrix.FinSuppMatrix.single c d 1 =
      Matrix.FinSuppMatrix.single a d (A.entry b c) := by
  classical
  ext r s
  rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_rowSupport_subset (F := {c})
    (Matrix.FinSuppMatrix.rowSupport_single_subset c d 1)]
  simp only [Finset.sum_singleton]
  rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_colSupport_subset (F := {b})
    (Matrix.FinSuppMatrix.colSupport_single_subset a b 1)]
  simp only [Finset.sum_singleton, Matrix.FinSuppMatrix.entry_single]
  by_cases har : a = r <;> by_cases hds : d = s <;> simp [har, hds]

/-- If `z = noExitCycleMatrixHom k V N` lies in a two-sided ideal `I`, then every entry
`evalLaurent γ ((N.component γ).entry p q)` belongs to `I`. -/
theorem evalLaurent_entry_mem_of_matrixHom_mem
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)}
    {N : Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
      (fun _ ↦ LaurentPolynomial k)}
    (hN : noExitCycleMatrixHom k V N ∈ I)
    (γ : NoExitCycleClass V) (p q : NoExitTargetPath γ) :
    evalLaurent (k := k) γ ((N.component γ).entry p q) ∈ I := by
  let L := Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
    (Matrix.FinSuppMatrix.single (NoExitTargetPath.nil γ) p (1 : LaurentPolynomial k))
  let R := Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
    (Matrix.FinSuppMatrix.single q (NoExitTargetPath.nil γ) (1 : LaurentPolynomial k))
  have hprod : L * N * R =
      Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
        (Matrix.FinSuppMatrix.single (NoExitTargetPath.nil γ) (NoExitTargetPath.nil γ)
          ((N.component γ).entry p q)) := by
    apply Matrix.DirectSumFinSupp.ext
    intro γ'
    by_cases hγ : γ' = γ
    · subst hγ
      rw [Matrix.DirectSumFinSupp.component_mul, Matrix.DirectSumFinSupp.component_mul,
        Matrix.DirectSumFinSupp.component_of_same, Matrix.DirectSumFinSupp.component_of_same,
        Matrix.DirectSumFinSupp.component_of_same]
      exact single_mul_matrix_mul_single (NoExitTargetPath.nil γ') p q (NoExitTargetPath.nil γ')
        (N.component γ')
    · rw [Matrix.DirectSumFinSupp.component_mul, Matrix.DirectSumFinSupp.component_mul,
        Matrix.DirectSumFinSupp.component_of_ne hγ, Matrix.DirectSumFinSupp.component_of_ne hγ,
        Matrix.DirectSumFinSupp.component_of_ne hγ, zero_mul, zero_mul]
  have hmem : noExitCycleMatrixHom k V (L * N * R) ∈ I := by
    rw [map_mul, map_mul]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hN)
  rw [hprod, noExitCycleMatrixHom_of_single] at hmem
  change vertex (k := k) γ.baseVertex * evalLaurent γ ((N.component γ).entry p q) *
    vertex γ.baseVertex ∈ I at hmem
  rwa [vertex_mul_evalLaurent, evalLaurent_mul_vertex] at hmem

/-! #### Matrix-Entry Extraction via `hereditaryQuotientHom` -/

section EntryExtraction

private theorem noExitCycleRep_realPath_nil' (γ : NoExitCycleClass V)
    (p : NoExitTargetPath γ) :
    noExitCycleRep k γ (realPath p.path) (Finsupp.single (NoExitTargetPath.nil γ) 1) =
      Finsupp.single p 1 := by
  classical
  have h := noExitCycleRep_matrixHom_apply k γ
    (Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
      (Matrix.FinSuppMatrix.single p (NoExitTargetPath.nil γ) 1))
  ext r
  have hr := h r (NoExitTargetPath.nil γ)
  rw [noExitCycleMatrixHom_of_single, evalLaurent_one, realPath_mul_vertex] at hr
  change noExitCycleRep k γ (realPath p.path * vertex γ.baseVertex)
      (Finsupp.single (NoExitTargetPath.nil γ) 1) r = _ at hr
  rw [realPath_mul_vertex, Matrix.DirectSumFinSupp.component_of_same] at hr
  rw [hr, Finsupp.single_apply]
  by_cases hpr : p = r
  · subst hpr; simp
  · rw [ite_eq_right (Ne.symm hpr),
      Matrix.FinSuppMatrix.entry_single_of_ne (fun hc ↦ hpr (Prod.mk.inj hc).1)]

private theorem noExitCycleRep_ghostPath_single' (γ : NoExitCycleClass V)
    (p q : NoExitTargetPath γ) :
    noExitCycleRep k γ (ghostPath p.path) (Finsupp.single q 1) =
      @ite _ (q = p) (Classical.propDecidable _)
        (Finsupp.single (NoExitTargetPath.nil γ) 1) 0 := by
  rw [← noExitCycleRep_realPath_nil' γ q]
  change (noExitCycleRep k γ (ghostPath p.path) * noExitCycleRep k γ (realPath q.path))
    (Finsupp.single (NoExitTargetPath.nil γ) 1) = _
  rw [← map_mul]
  by_cases h : q = p
  · subst h
    rw [ite_eq_left rfl, ghostPath_mul_realPath_self]
    exact noExitCycleRep_realPath_nil' γ (NoExitTargetPath.nil γ)
  · rw [ite_eq_right h,
      ghostPath_mul_realPath_targetPath_of_ne p q
        (fun heq ↦ h (eq_of_heq (Sigma.mk.inj heq).2).symm),
      map_zero, LinearMap.zero_apply]

private theorem noExitCycleRep_evalLaurent_nil' (γ : NoExitCycleClass V)
    (f : LaurentPolynomial k) :
    noExitCycleRep k γ (evalLaurent γ f) (Finsupp.single (NoExitTargetPath.nil γ) 1)
      (NoExitTargetPath.nil γ) = f := by
  have h := noExitCycleRep_matrixHom_apply k γ
    (Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
      (Matrix.FinSuppMatrix.single (NoExitTargetPath.nil γ) (NoExitTargetPath.nil γ) f))
    (NoExitTargetPath.nil γ) (NoExitTargetPath.nil γ)
  rw [noExitCycleMatrixHom_of_single] at h
  change noExitCycleRep k γ (vertex γ.baseVertex * evalLaurent γ f * vertex γ.baseVertex)
      (Finsupp.single (NoExitTargetPath.nil γ) 1) (NoExitTargetPath.nil γ) = _ at h
  rw [vertex_mul_evalLaurent, evalLaurent_mul_vertex, Matrix.DirectSumFinSupp.component_of_same,
    Matrix.FinSuppMatrix.entry_single_same] at h
  exact h

private theorem noExitCycleRep_ghost_mul_x_mul_real (γ : NoExitCycleClass V)
    (x : RowFiniteLeavittPathAlgebra k V) (p q : NoExitTargetPath γ) :
    noExitCycleRep k γ (ghostPath p.path * x * realPath q.path)
        (Finsupp.single (NoExitTargetPath.nil γ) 1) (NoExitTargetPath.nil γ) =
      noExitCycleRep k γ x (Finsupp.single q 1) p := by
  classical
  rw [map_mul, map_mul]
  change noExitCycleRep k γ (ghostPath p.path)
    (noExitCycleRep k γ x (noExitCycleRep k γ (realPath q.path)
      (Finsupp.single (NoExitTargetPath.nil γ) 1))) (NoExitTargetPath.nil γ) = _
  rw [noExitCycleRep_realPath_nil']
  set w := noExitCycleRep k γ x (Finsupp.single q 1)
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  change (FunLike.evalAddMonoidHom (NoExitTargetPath γ →₀ LaurentPolynomial k)
      (NoExitTargetPath.nil γ)) (∑ r ∈ w.support, _) = _
  rw [map_sum]
  have hterm : ∀ r : NoExitTargetPath γ,
      FunLike.evalAddMonoidHom (NoExitTargetPath γ →₀ LaurentPolynomial k)
        (NoExitTargetPath.nil γ)
        (noExitCycleRep k γ (ghostPath p.path) (Finsupp.single r (w r))) =
      if r = p then w p else 0 := fun r ↦ by
    rw [FunLike.evalAddMonoidHom_apply]
    have hsm : Finsupp.single r (w r) = w r • Finsupp.single r (1 : LaurentPolynomial k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, noExitCycleRep_smul_laurent, noExitCycleRep_ghostPath_single']
    by_cases hr : r = p
    · subst hr; simp
    · simp [hr]
  simp_rw [hterm]
  by_cases hp : p ∈ w.support
  · rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hne; exact ite_eq_right hne
    · intro hnot; exact False.elim (hnot hp)
  · rw [Finsupp.notMem_support_iff.mp hp]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hne : r ≠ p := fun h ↦ hp (h ▸ hr)
    exact ite_eq_right hne

/-- Lifting a path in `V` whose terminal vertex lies outside a hereditary set `H` into
`HereditaryCompl H`. -/
private def liftPathCompl {H : HereditarySaturatedSet V} {u : V} :
    ∀ {w : V} (p : Path u w) (hw : w ∉ H),
      Path (⟨u, fun hu ↦ hw (H.mem_of_path hu p)⟩ : HereditaryCompl (H : Set V)) ⟨w, hw⟩
  | _, .nil, _ => Path.nil
  | _, .cons p' e, hw =>
    let hw' : _ ∉ H := fun h ↦ hw (H.mem_of_hom h e)
    (liftPathCompl p' hw').cons e

private theorem mapPath_liftPathCompl {H : HereditarySaturatedSet V} {u w : V} (p : Path u w)
    (hw : w ∉ H) :
    (HereditaryCompl.incl (H : Set V)).mapPath (liftPathCompl (H := H) p hw) = p := by
  induction p with
  | nil => rfl
  | cons p' e ih =>
    change ((HereditaryCompl.incl (H : Set V)).mapPath
      (liftPathCompl (H := H) p' (fun h ↦ hw (H.mem_of_hom h e)))).cons e = p'.cons e
    exact congrArg (fun q ↦ q.cons e) (ih (fun h ↦ hw (H.mem_of_hom h e)))

private theorem hereditaryQuotientHom_ghostPath_mapPath (H : HereditarySaturatedSet V)
    {u w : HereditaryCompl (H : Set V)} (p : Path u w) :
    hereditaryQuotientHom k H (ghostPath ((HereditaryCompl.incl (H : Set V)).mapPath p)) =
      ghostPath p := by
  induction p with
  | nil => exact hereditaryQuotientHom_vertex_of_notMem k H u.notMem
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, ghostPath_cons, map_mul, ih, ghostPath_cons]
    congr 1
    exact hereditaryQuotientHom_ghost_of_notMem k H e

private theorem isNoExitCycle_liftPathCompl {H : HereditarySaturatedSet V} {v : V} {c : Path v v}
    (hc : c.IsNoExitCycle) (hv : v ∉ H) : (liftPathCompl (H := H) c hv).IsNoExitCycle := by
  set c' := liftPathCompl (H := H) c hv
  have hmap : (HereditaryCompl.incl (H : Set V)).mapPath c' = c :=
    mapPath_liftPathCompl (H := H) c hv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hlen := HereditaryCompl.length_mapPath c'
    rw [hmap] at hlen
    rw [← hlen]
    exact hc.length_pos
  · have hverts : c.vertices = c'.vertices.map (HereditaryCompl.incl (H : Set V)).obj := by
      have h1 := HereditaryCompl.vertices_mapPath c'
      rwa [hmap] at h1
    have hnodup := hc.isCycle.2
    rw [hverts, ← List.map_dropLast] at hnodup
    exact List.Nodup.of_map _ hnodup
  · intro hexit
    obtain ⟨a, b, w, c₁, e, c₂, f, heq, hfe⟩ := Path.hasExit_iff.mp hexit
    apply hc.not_hasExit
    refine Path.hasExit_iff.mpr ⟨a.val, b.val, w.val,
      (HereditaryCompl.incl (H : Set V)).mapPath c₁, e,
      (HereditaryCompl.incl (H : Set V)).mapPath c₂, f, ?_, ?_⟩
    · rw [← hmap, heq, Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]; rfl
    · intro hstar
      exact hfe (HereditaryCompl.starEmbedding a |>.injective hstar)

private theorem noExitCycleRep_eq_zero_of_mem_vertexIdeal
    {H : HereditarySaturatedSet V} {γ : NoExitCycleClass V} (hγ : γ.baseVertex ∉ H)
    {z : RowFiniteLeavittPathAlgebra k V} (hz : z ∈ vertexIdeal k (H : Set V)) :
    noExitCycleRep k γ z = 0 := by
  induction hz using TwoSidedIdeal.span_induction with
  | mem _ hy =>
    rcases hy with ⟨u, hu, rfl⟩
    apply LinearMap.ext fun v ↦ ?_
    rw [LinearMap.zero_apply, ← Finsupp.sum_single v, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hsm : Finsupp.single p (v p) = v p • Finsupp.single p (1 : LaurentPolynomial k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, noExitCycleRep_smul_laurent, ← noExitCycleRep_realPath_nil' γ p]
    change v p • ((noExitCycleRep k γ (vertex u) * noExitCycleRep k γ (realPath p.path))
      (Finsupp.single (NoExitTargetPath.nil γ) 1)) = 0
    rw [← map_mul]
    have hne : u ≠ p.source := fun hup ↦ hγ (H.mem_of_path (hup ▸ hu) p.path)
    have h0 : vertex (k := k) u * realPath p.path = 0 := by
      rw [← vertex_mul_realPath p.path, ← mul_assoc, vertex_mul_vertex_of_ne hne, zero_mul]
    rw [h0, map_zero, LinearMap.zero_apply, smul_zero]
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | neg _ _ ih => rw [map_neg, ih, neg_zero]
  | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
  | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]

/-- Every element of `noExitCycleIdeal k W` sandwiched by a no-exit cycle vertex `u ∈ P_c(W)`
equals a Laurent polynomial evaluated along the unique no-exit cycle `c : Path u u`. -/
private theorem vertex_mul_noExitCycleIdeal_mul_vertex_eq_eval
    {W : Type u} [Quiver.{v} W] {u : W} (hu : u ∈ noExitCycleVertices W)
    {c : Path u u} (hc : c.IsNoExitCycle)
    {y : RowFiniteLeavittPathAlgebra k W} (hy : y ∈ noExitCycleIdeal k W) :
    ∃ f : LaurentPolynomial k,
      vertex (k := k) u * y * vertex u =
        f.coeff.sum fun m r ↦ r •
          (match m with
            | Int.ofNat n => realPath (c.cyclePowNat n)
            | Int.negSucc n => ghostPath (c.cyclePowNat (n + 1))) := by
  classical
  have hy' : y ∈ Set.range (noExitCycleMatrixHom k W) :=
    (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := W)) y).mpr hy
  obtain ⟨M, rfl⟩ := hy'
  let γ : NoExitCycleClass W := NoExitCycleClass.mk hu
  have hu_cyc : u ∈ γ.baseCycle.vertices := NoExitCycleClass.mem_baseCycle_vertices hu
  have hex_rot : ∀ (γ₀ : NoExitCycleClass W), u ∈ γ₀.baseCycle.vertices →
      ∃ (r₁ : Path u γ₀.baseVertex) (q₀ : Path γ₀.baseVertex u),
        γ₀.baseVertex ∉ r₁.vertices.dropLast ∧ ¬ r₁.HasExit ∧ ¬ q₀.HasExit ∧
        γ₀.baseCycle = q₀.comp r₁ ∧ c = r₁.comp q₀ := fun γ₀ hu₀ ↦ by
    by_cases huv : u = γ₀.baseVertex
    · cases huv
      have hc_eq : c = γ₀.baseCycle :=
        γ₀.isNoExitCycle_baseCycle.eq_of_isReturnPath hc.isCycle.isReturnPath
      refine ⟨Path.nil, γ₀.baseCycle, by simp, by simp,
        γ₀.isNoExitCycle_baseCycle.not_hasExit, by simp, by simp [hc_eq]⟩
    · obtain ⟨q₀, r₁, hsplit⟩ := γ₀.baseCycle.exists_eq_comp_of_mem_vertices hu₀
      have hq₀_pos : 0 < q₀.length := by
        by_contra h0
        exact huv (Path.eq_of_length_zero q₀ (Nat.eq_zero_of_not_pos h0)).symm
      have hr₁_no : ¬ r₁.HasExit := fun h ↦
        γ₀.isNoExitCycle_baseCycle.not_hasExit (hsplit ▸ (Path.hasExit_comp q₀ r₁).mpr (Or.inr h))
      have hq₀_no : ¬ q₀.HasExit := fun h ↦
        γ₀.isNoExitCycle_baseCycle.not_hasExit (hsplit ▸ (Path.hasExit_comp q₀ r₁).mpr (Or.inl h))
      have hr₁_dl : γ₀.baseVertex ∉ r₁.vertices.dropLast := by
        have hnodup := γ₀.isNoExitCycle_baseCycle.isCycle.2
        have hdl : γ₀.baseCycle.vertices.dropLast =
            q₀.vertices.dropLast ++ r₁.vertices.dropLast := by
          rw [hsplit, Path.vertices_comp]
          exact List.dropLast_append_of_ne_nil r₁.vertices_ne_nil
        rw [hdl, List.nodup_append] at hnodup
        have h1 : γ₀.baseVertex ∈ q₀.vertices.dropLast := by
          obtain ⟨_, e, t, ht⟩ := Path.exists_toPath_comp_of_length_pos hq₀_pos
          have hqdl : q₀.vertices.dropLast = γ₀.baseVertex :: t.vertices.dropLast := by
            rw [ht, Path.vertices_comp, Path.vertices_toPath]
            exact List.dropLast_cons_of_ne_nil t.vertices_ne_nil
          rw [hqdl]
          exact List.mem_cons_self ..
        exact fun h2 ↦ hnodup.2.2 γ₀.baseVertex h1 γ₀.baseVertex h2 rfl
      have hrot_cyc : (r₁.comp q₀).IsNoExitCycle :=
        (Path.isNoExitCycle_comp_comm q₀ r₁).mp (hsplit ▸ γ₀.isNoExitCycle_baseCycle)
      have hc_eq : c = r₁.comp q₀ := hrot_cyc.eq_of_isReturnPath hc.isCycle.isReturnPath
      exact ⟨r₁, q₀, hr₁_dl, hr₁_no, hq₀_no, hsplit, hc_eq⟩
  obtain ⟨r₁, q₀, hr₁_dl, hr₁_no, hq₀_no, hbase_eq, hc_eq⟩ := hex_rot γ hu_cyc
  let p₀ : NoExitTargetPath γ := ⟨u, r₁, hr₁_dl⟩
  have hvu_eq : vertex (k := k) u = realPath r₁ * ghostPath r₁ :=
    (realPath_mul_ghostPath_of_not_hasExit hr₁_no).symm
  have hsand : vertex (k := k) u * noExitCycleMatrixHom k W M * vertex u =
      realPath r₁ * evalLaurent γ ((M.component γ).entry p₀ p₀) * ghostPath r₁ := by
    have hp_unit : realPath (k := k) r₁ * ghostPath r₁ =
        noExitCycleMatrixHom k W
          (Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
            (Matrix.FinSuppMatrix.single p₀ p₀ 1)) := by
      rw [noExitCycleMatrixHom_of_single, evalLaurent_one, realPath_mul_vertex]
    rw [hvu_eq, hp_unit, ← map_mul, ← map_mul]
    have hmat :
        Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
            (Matrix.FinSuppMatrix.single p₀ p₀ (1 : LaurentPolynomial k)) * M *
          Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
            (Matrix.FinSuppMatrix.single p₀ p₀ 1) =
        Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
          (Matrix.FinSuppMatrix.single p₀ p₀ ((M.component γ).entry p₀ p₀)) := by
      apply Matrix.DirectSumFinSupp.ext
      intro γ'
      by_cases hγ' : γ' = γ
      · cases hγ'
        rw [Matrix.DirectSumFinSupp.component_mul, Matrix.DirectSumFinSupp.component_mul,
          Matrix.DirectSumFinSupp.component_of_same, Matrix.DirectSumFinSupp.component_of_same]
        exact single_mul_matrix_mul_single p₀ p₀ p₀ p₀ (M.component γ)
      · rw [Matrix.DirectSumFinSupp.component_mul, Matrix.DirectSumFinSupp.component_mul,
          Matrix.DirectSumFinSupp.component_of_ne hγ', Matrix.DirectSumFinSupp.component_of_ne hγ',
          zero_mul, zero_mul]
    rw [hmat, noExitCycleMatrixHom_of_single]
  refine ⟨(M.component γ).entry p₀ p₀, ?_⟩
  rw [hsand, evalLaurent_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  have hreal_pow : ∀ n : ℕ,
      realPath (k := k) r₁ * realPath (γ.baseCycle.cyclePowNat n) * ghostPath r₁ =
        realPath (c.cyclePowNat n) := by
    intro n
    induction n with
    | zero =>
      simp only [Path.cyclePowNat_zero, realPath_nil, realPath_mul_vertex,
        realPath_mul_ghostPath_of_not_hasExit hr₁_no]
    | succ n ih =>
      rw [Path.cyclePowNat_succ, Path.cyclePowNat_succ, realPath_comp, realPath_comp, ← ih]
      have hstep : realPath (k := k) r₁ * realPath (q₀.comp r₁) * ghostPath r₁ = realPath c := by
        rw [realPath_comp, hc_eq, realPath_comp]
        calc realPath (k := k) r₁ * (realPath q₀ * realPath r₁) * ghostPath r₁
            = realPath r₁ * realPath q₀ * (realPath r₁ * ghostPath r₁) := by simp only [mul_assoc]
          _ = realPath r₁ * realPath q₀ * vertex u := by
              rw [realPath_mul_ghostPath_of_not_hasExit hr₁_no]
          _ = realPath r₁ * realPath q₀ := by rw [mul_assoc, realPath_mul_vertex]
      calc realPath (k := k) r₁ * (realPath (γ.baseCycle.cyclePowNat n) * realPath γ.baseCycle) *
              ghostPath r₁
          = (realPath r₁ * realPath (γ.baseCycle.cyclePowNat n)) *
              (vertex γ.baseVertex * realPath γ.baseCycle) * ghostPath r₁ := by
              rw [vertex_mul_realPath]; simp only [mul_assoc]
        _ = (realPath r₁ * realPath (γ.baseCycle.cyclePowNat n)) *
              ((ghostPath r₁ * realPath r₁) * realPath γ.baseCycle) * ghostPath r₁ := by
              rw [ghostPath_mul_realPath_self]
        _ = (realPath r₁ * realPath (γ.baseCycle.cyclePowNat n) * ghostPath r₁) *
              (realPath r₁ * realPath (q₀.comp r₁) * ghostPath r₁) := by
              rw [hbase_eq]; simp only [mul_assoc]
        _ = (realPath r₁ * realPath (γ.baseCycle.cyclePowNat n) * ghostPath r₁) *
              realPath c := by rw [hstep]
  have hghost_pow : ∀ n : ℕ,
      realPath (k := k) r₁ * ghostPath (γ.baseCycle.cyclePowNat n) * ghostPath r₁ =
        ghostPath (c.cyclePowNat n) := fun n ↦ by
    have h := congrArg (invol k W) (hreal_pow n)
    simp only [invol_mul, invol_realPath, invol_ghostPath] at h
    simpa only [mul_assoc] using h
  cases m with
  | ofNat n => exact hreal_pow n
  | negSucc n => exact hghost_pow (n + 1)

/-- **Key Matrix-Entry Lemma**: over a field `K` and row-finite quiver `V`, if a no-exit cycle
class `γ` satisfies `γ.baseVertex ∉ vertexTrace I`, then for every `x ∈ I` and every pair of target
paths `p, q : NoExitTargetPath γ`, the `(p, q)` matrix entry of `noExitCycleRep K γ x` belongs to
`cycleIdeal I γ`. -/
theorem noExitCycleRep_entry_mem_cycleIdeal
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V)
    {I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V)}
    {γ : NoExitCycleClass V} (hγ : γ.baseVertex ∉ vertexTrace I)
    {x : RowFiniteLeavittPathAlgebra K V} (hx : x ∈ I) (p q : NoExitTargetPath γ) :
    noExitCycleRep K γ x (Finsupp.single q 1) p ∈ cycleIdeal I γ := by
  let H : HereditarySaturatedSet V := vertexTraceHS I
  let π := hereditaryQuotientHom K H
  have hγH : γ.baseVertex ∉ H := hγ
  let c' := liftPathCompl (H := H) γ.baseCycle hγH
  have hc'_no : c'.IsNoExitCycle := isNoExitCycle_liftPathCompl γ.isNoExitCycle_baseCycle hγH
  have hc'_map : (HereditaryCompl.incl (H : Set V)).mapPath c' = γ.baseCycle :=
    mapPath_liftPathCompl (H := H) γ.baseCycle hγH
  let u' : HereditaryCompl (H : Set V) := ⟨γ.baseVertex, hγH⟩
  have hu'_mem : u' ∈ noExitCycleVertices (HereditaryCompl (H : Set V)) :=
    mem_noExitCycleVertices_iff_exists_based.mpr ⟨c', hc'_no⟩
  let y : RowFiniteLeavittPathAlgebra K V := ghostPath p.path * x * realPath q.path
  have hyI : y ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ hx)
  have hπy_mem : π y ∈ noExitCycleIdeal K (HereditaryCompl (vertexTrace I)) :=
    map_hereditaryQuotientHom_vertexTraceHS_le_noExitCycleIdeal hrow I
      (TwoSidedIdeal.subset_span ⟨y, hyI, rfl⟩)
  obtain ⟨f, hf⟩ := vertex_mul_noExitCycleIdeal_mul_vertex_eq_eval hu'_mem hc'_no hπy_mem
  have hπy_eq : π y = vertex (k := K) u' * π y * vertex u' := by
    have hy_v : y = vertex (k := K) γ.baseVertex * y * vertex γ.baseVertex := by
      calc y = (vertex γ.baseVertex * ghostPath p.path) * x *
            (realPath q.path * vertex γ.baseVertex) := by
              rw [vertex_mul_ghostPath, realPath_mul_vertex]
        _ = vertex γ.baseVertex * y * vertex γ.baseVertex := by simp only [y, mul_assoc]
    conv_lhs => rw [hy_v]
    rw [map_mul, map_mul, hereditaryQuotientHom_vertex_of_notMem K H hγH]
  have hπ_real_pow : ∀ n : ℕ,
      π (realPath (γ.baseCycle.cyclePowNat n)) = realPath (c'.cyclePowNat n) := by
    intro n
    induction n with
    | zero =>
      exact hereditaryQuotientHom_vertex_of_notMem K H hγH
    | succ n ih =>
      rw [Path.cyclePowNat_succ, Path.cyclePowNat_succ, realPath_comp, realPath_comp, map_mul, ih]
      congr 1
      have h1 := hereditaryQuotientHom_realPath_mapPath K H c'
      rwa [hc'_map] at h1
  have hπ_ghost_pow : ∀ n : ℕ,
      π (ghostPath (γ.baseCycle.cyclePowNat n)) = ghostPath (c'.cyclePowNat n) := by
    intro n
    induction n with
    | zero =>
      exact hereditaryQuotientHom_vertex_of_notMem K H hγH
    | succ n ih =>
      rw [Path.cyclePowNat_succ, Path.cyclePowNat_succ, ghostPath_comp, ghostPath_comp, map_mul, ih]
      congr 1
      have h1 := hereditaryQuotientHom_ghostPath_mapPath (k := K) H c'
      rwa [hc'_map] at h1
  have hπeval : π (evalLaurent γ f) =
      f.coeff.sum fun m r ↦ r •
        (match m with
          | Int.ofNat n => realPath (c'.cyclePowNat n)
          | Int.negSucc n => ghostPath (c'.cyclePowNat (n + 1))) := by
    rw [evalLaurent_def, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul]
    congr 1
    cases m with
    | ofNat n => exact hπ_real_pow n
    | negSucc n => exact hπ_ghost_pow (n + 1)
  have hdiff_ker : y - evalLaurent γ f ∈ vertexIdeal K (H : Set V) := by
    rw [← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, hπy_eq, hf, hπeval, sub_self]
  have hf_mem : f ∈ cycleIdeal I γ := by
    rw [mem_cycleIdeal_iff]
    have hmem := I.sub_mem hyI (vertexIdeal_vertexTrace_le I hdiff_ker)
    rwa [sub_sub_cancel] at hmem
  have hrep_eq : noExitCycleRep K γ x (Finsupp.single q 1) p = f := by
    have h0 : noExitCycleRep K γ (y - evalLaurent γ f) = 0 :=
      noExitCycleRep_eq_zero_of_mem_vertexIdeal hγH hdiff_ker
    have heval := congrArg
      (fun T : Module.End K (NoExitTargetPath γ →₀ LaurentPolynomial K) ↦
        T (Finsupp.single (NoExitTargetPath.nil γ) 1) (NoExitTargetPath.nil γ)) h0
    rw [map_sub, LinearMap.sub_apply, sub_apply, LinearMap.zero_apply, zero_apply,
      sub_eq_zero, noExitCycleRep_ghost_mul_x_mul_real, noExitCycleRep_evalLaurent_nil'] at heval
    exact heval
  rwa [hrep_eq]

end EntryExtraction

end CycleIdeals

/-! ### 5. Commutativity of Ideal Multiplication (Rangaswamy 2017, Theorem 3.4) -/

section IdealMulComm

/-- Helper: if `vertexTrace I ∩ vertexTrace J = ∅`, then `I * J ≤ J * I`. -/
private theorem twoSidedIdeal_mul_le_of_disjoint_vertexTrace
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V)
    {I J : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V)}
    (hdisj : vertexTrace I ∩ vertexTrace J = ∅) :
    I * J ≤ J * I := by
  have hno_IJ : ∀ u : V, vertex (k := K) u ∉ I * J := fun u hu ↦ by
    have huI : u ∈ vertexTrace I := TwoSidedIdeal.mul_le_left hu
    have huJ : u ∈ vertexTrace J := TwoSidedIdeal.mul_le_right hu
    have : u ∈ (∅ : Set V) := hdisj ▸ ⟨huI, huJ⟩
    exact this
  have hIJ_le : I * J ≤ noExitCycleIdeal K V :=
    le_noExitCycleIdeal_of_forall_vertex_notMem hrow hno_IJ
  intro z hz
  have hz' : z ∈ Set.range (noExitCycleMatrixHom K V) :=
    (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := K) (V := V)) z).mpr (hIJ_le hz)
  obtain ⟨N, rfl⟩ := hz'
  rw [noExitCycleMatrixHom_apply]
  refine TwoSidedIdeal.finsetSum_mem (J * I) _ _ fun γ _ ↦ ?_
  rw [← Matrix.FinSuppMatrix.sum_single_eq (N.component γ), evalMatrixComponent_sum]
  refine TwoSidedIdeal.finsetSum_mem (J * I) _ _ fun pq _ ↦ ?_
  rw [evalMatrixComponent_single]
  refine (J * I).mul_mem_right _ _ ((J * I).mul_mem_left _ _ ?_)
  set f : LaurentPolynomial K := (N.component γ).entry pq.1 pq.2
  have hf_IJ : evalLaurent (k := K) γ f ∈ I * J :=
    evalLaurent_entry_mem_of_matrixHom_mem hz γ pq.1 pq.2
  by_cases hγI : γ.baseVertex ∈ vertexTrace I
  · rw [← evalLaurent_mul_vertex]
    exact TwoSidedIdeal.mul_mem_mul (TwoSidedIdeal.mul_le_right hf_IJ) hγI
  · by_cases hγJ : γ.baseVertex ∈ vertexTrace J
    · rw [← vertex_mul_evalLaurent]
      exact TwoSidedIdeal.mul_mem_mul hγJ (TwoSidedIdeal.mul_le_left hf_IJ)
    · have hf_mul : f ∈ cycleIdeal I γ * cycleIdeal J γ := by
        have hrep : noExitCycleRep K γ (noExitCycleMatrixHom K V N)
            (Finsupp.single pq.2 1) pq.1 = f :=
          noExitCycleRep_matrixHom_apply K γ N pq.1 pq.2
        rw [← hrep]
        refine TwoSidedIdeal.mul_induction_on hz (fun a ha b hb ↦ ?_) ?_ ?_ ?_
        · rw [noExitCycleRep_mul_entry]
          refine Submodule.sum_mem _ fun r _ ↦ ?_
          exact Ideal.mul_mem_mul
            (noExitCycleRep_entry_mem_cycleIdeal hrow hγI ha pq.1 r)
            (noExitCycleRep_entry_mem_cycleIdeal hrow hγJ hb r pq.2)
        · simp
        · intro a b ha hb
          rw [map_add, LinearMap.add_apply, add_apply]
          exact Submodule.add_mem _ ha hb
        · intro a ha
          rw [map_neg, LinearMap.neg_apply, neg_apply]
          exact Submodule.neg_mem _ ha
      rw [Ideal.mul_comm] at hf_mul
      refine Submodule.mul_induction_on hf_mul (fun g hg h hh ↦ ?_) ?_
      · rw [evalLaurent_mul]
        exact TwoSidedIdeal.mul_mem_mul hg hh
      · intro g₁ g₂ h₁ h₂
        rw [evalLaurent_add]
        exact (J * I).add_mem h₁ h₂

/-- **Rangaswamy (2017), Theorem 3.4**: Multiplication of two-sided ideals in a row-finite
unweighted Leavitt path algebra over a field is commutative (`I * J = J * I`). -/
theorem twoSidedIdeal_mul_comm
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V)
    (I J : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V)) :
    I * J = J * I := by
  have hle : ∀ A B : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V), A * B ≤ B * A := by
    intro A B
    let H : HereditarySaturatedSet V := vertexTraceHS (A ⊓ B)
    let π := hereditaryQuotientHom K H
    have hsurj : Function.Surjective π := hereditaryQuotientHom_surjective K H
    have hker_BA : TwoSidedIdeal.ker π ≤ B * A := by
      rw [ker_hereditaryQuotientHom hrow H]
      change vertexIdeal K (vertexTrace (A ⊓ B)) ≤ B * A
      rw [vertexTrace_inf, Set.inter_comm]
      exact vertexIdeal_inter_le_mul B A
    have hdisj : vertexTrace (A.map π) ∩ vertexTrace (B.map π) = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, mem_vertexTrace_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro huA huB
      rw [TwoSidedIdeal.mem_map_iff_of_surjective hsurj] at huA huB
      obtain ⟨a, haA, ha⟩ := huA
      obtain ⟨b, hbB, hb⟩ := huB
      have ha_sub : a - vertex u.val ∈ vertexIdeal K (H : Set V) := by
        rw [← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, ha,
          hereditaryQuotientHom_vertex_of_notMem K H u.notMem, sub_self]
      have hb_sub : b - vertex u.val ∈ vertexIdeal K (H : Set V) := by
        rw [← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, hb,
          hereditaryQuotientHom_vertex_of_notMem K H u.notMem, sub_self]
      have hvA : vertex (k := K) u.val ∈ A := by
        have h1 := A.sub_mem haA ((vertexIdeal_vertexTrace_le (A ⊓ B) ha_sub |>
          (TwoSidedIdeal.mem_inf _).mp).1)
        rwa [sub_sub_cancel] at h1
      have hvB : vertex (k := K) u.val ∈ B := by
        have h1 := B.sub_mem hbB ((vertexIdeal_vertexTrace_le (A ⊓ B) hb_sub |>
          (TwoSidedIdeal.mem_inf _).mp).2)
        rwa [sub_sub_cancel] at h1
      exact u.notMem ((TwoSidedIdeal.mem_inf _).mpr ⟨hvA, hvB⟩)
    have hmap_le : (A * B).map π ≤ (B * A).map π := by
      rw [TwoSidedIdeal.map_mul_of_surjective π hsurj, TwoSidedIdeal.map_mul_of_surjective π hsurj]
      exact twoSidedIdeal_mul_le_of_disjoint_vertexTrace (hrow.hereditaryCompl _) hdisj
    have hcomap := TwoSidedIdeal.comap_le_comap π hmap_le
    rw [TwoSidedIdeal.comap_map_eq_self_of_ker_le π hsurj hker_BA] at hcomap
    have hle_comap : A * B ≤ ((A * B).map π).comap π := by
      rw [TwoSidedIdeal.comap_map_of_surjective π hsurj]
      exact le_sup_left
    exact hle_comap.trans hcomap
  exact le_antisymm (hle I J) (hle J I)

end IdealMulComm

/-! ### 6. Distributivity of the Ideal Lattice (Rangaswamy 2017, Theorem 4.3) -/

section IdealDistrib

/-- **Rangaswamy (2017), Theorem 4.3**: The lattice of two-sided ideals of a row-finite unweighted
Leavitt path algebra over a field is distributive (`IsDistribLattice`). -/
theorem isDistribLattice_twoSidedIdeal
    {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V) :
    IsDistribLattice (TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V)) := by
  refine IsDistribLattice.of_inf_sup_le fun I J L ↦ ?_
  let M : TwoSidedIdeal (RowFiniteLeavittPathAlgebra K V) := (I ⊓ J) ⊔ (I ⊓ L)
  let H : HereditarySaturatedSet V := vertexTraceHS M
  let π := hereditaryQuotientHom K H
  have hsurj : Function.Surjective π := hereditaryQuotientHom_surjective K H
  have hker_M : TwoSidedIdeal.ker π ≤ M := by
    rw [ker_hereditaryQuotientHom hrow H]
    exact vertexIdeal_vertexTrace_le M
  have hmod_J : I.map π ⊓ J.map π ≤ M.map π := by
    intro y hy
    obtain ⟨hyI, hyJ⟩ := (TwoSidedIdeal.mem_inf _).mp hy
    rw [TwoSidedIdeal.mem_map_iff_of_surjective hsurj] at hyI hyJ ⊢
    obtain ⟨x, hxI, rfl⟩ := hyI
    obtain ⟨w, hwJ, hwx⟩ := hyJ
    have hdiff : x - w ∈ TwoSidedIdeal.ker π := by
      rw [TwoSidedIdeal.mem_ker, map_sub, hwx, sub_self]
    obtain ⟨m₁, hm₁, m₂, hm₂, hmeq⟩ := TwoSidedIdeal.mem_sup.mp (hker_M hdiff)
    have hx_sub : x - m₂ ∈ I ⊓ J := by
      refine (TwoSidedIdeal.mem_inf _).mpr ⟨I.sub_mem hxI ((TwoSidedIdeal.mem_inf _).mp hm₂).1, ?_⟩
      have heq : x - m₂ = w + m₁ := by
        have h1 : x - w = m₁ + m₂ := hmeq.symm
        calc x - m₂ = (x - w) + w - m₂ := by abel
          _ = (m₁ + m₂) + w - m₂ := by rw [h1]
          _ = w + m₁ := by abel
      rw [heq]
      exact J.add_mem hwJ ((TwoSidedIdeal.mem_inf _).mp hm₁).2
    have hxM : x ∈ M := by
      have heq : x = (x - m₂) + m₂ := (sub_add_cancel x m₂).symm
      rw [heq]
      exact TwoSidedIdeal.mem_sup.mpr ⟨x - m₂, hx_sub, m₂, hm₂, rfl⟩
    exact ⟨x, hxM, rfl⟩
  have hmod_L : I.map π ⊓ L.map π ≤ M.map π := by
    intro y hy
    obtain ⟨hyI, hyL⟩ := (TwoSidedIdeal.mem_inf _).mp hy
    rw [TwoSidedIdeal.mem_map_iff_of_surjective hsurj] at hyI hyL ⊢
    obtain ⟨x, hxI, rfl⟩ := hyI
    obtain ⟨w, hwL, hwx⟩ := hyL
    have hdiff : x - w ∈ TwoSidedIdeal.ker π := by
      rw [TwoSidedIdeal.mem_ker, map_sub, hwx, sub_self]
    obtain ⟨m₁, hm₁, m₂, hm₂, hmeq⟩ := TwoSidedIdeal.mem_sup.mp (hker_M hdiff)
    have hx_sub : x - m₁ ∈ I ⊓ L := by
      refine (TwoSidedIdeal.mem_inf _).mpr ⟨I.sub_mem hxI ((TwoSidedIdeal.mem_inf _).mp hm₁).1, ?_⟩
      have heq : x - m₁ = w + m₂ := by
        have h1 : x - w = m₁ + m₂ := hmeq.symm
        calc x - m₁ = (x - w) + w - m₁ := by abel
          _ = (m₁ + m₂) + w - m₁ := by rw [h1]
          _ = w + m₂ := by abel
      rw [heq]
      exact L.add_mem hwL ((TwoSidedIdeal.mem_inf _).mp hm₂).2
    have hxM : x ∈ M := by
      have heq : x = m₁ + (x - m₁) := (add_sub_cancel m₁ x).symm
      rw [heq]
      exact TwoSidedIdeal.mem_sup.mpr ⟨m₁, hm₁, x - m₁, hx_sub, rfl⟩
    exact ⟨x, hxM, rfl⟩
  have hno_vert : ∀ u : HereditaryCompl (H : Set V),
      vertex (k := K) u ∉ (I ⊓ (J ⊔ L)).map π := fun u hu ↦ by
    rw [TwoSidedIdeal.mem_map_iff_of_surjective hsurj] at hu
    obtain ⟨x, hx, hπx⟩ := hu
    have hdiff : x - vertex u.val ∈ vertexIdeal K (H : Set V) := by
      rw [← hereditaryQuotientHom_eq_zero_iff K hrow H, map_sub, hπx,
        hereditaryQuotientHom_vertex_of_notMem K H u.notMem, sub_self]
    have hM_le : M ≤ I ⊓ (J ⊔ L) :=
      sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right)
    have hv_in : vertex (k := K) u.val ∈ I ⊓ (J ⊔ L) := by
      have h1 := (I ⊓ (J ⊔ L)).sub_mem hx (hM_le (vertexIdeal_vertexTrace_le M hdiff))
      rwa [sub_sub_cancel] at h1
    have hv_M : u.val ∈ vertexTrace M := by
      rw [← vertexTrace_inf_sup]
      exact hv_in
    exact u.notMem hv_M
  have hle_noExit : (I ⊓ (J ⊔ L)).map π ≤ noExitCycleIdeal K (HereditaryCompl (H : Set V)) :=
    le_noExitCycleIdeal_of_forall_vertex_notMem (hrow.hereditaryCompl _) hno_vert
  have hmap_le : (I ⊓ (J ⊔ L)).map π ≤ M.map π := by
    intro z hz
    have hz' : z ∈ Set.range (noExitCycleMatrixHom K (HereditaryCompl (H : Set V))) :=
      (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := K)
        (V := HereditaryCompl (H : Set V))) z).mpr (hle_noExit hz)
    obtain ⟨N, rfl⟩ := hz'
    rw [noExitCycleMatrixHom_apply]
    refine TwoSidedIdeal.finsetSum_mem (M.map π) _ _ fun γ _ ↦ ?_
    rw [← Matrix.FinSuppMatrix.sum_single_eq (N.component γ), evalMatrixComponent_sum]
    refine TwoSidedIdeal.finsetSum_mem (M.map π) _ _ fun pq _ ↦ ?_
    rw [evalMatrixComponent_single]
    refine (M.map π).mul_mem_right _ _ ((M.map π).mul_mem_left _ _ ?_)
    set f : LaurentPolynomial K := (N.component γ).entry pq.1 pq.2
    have hf_mem : evalLaurent (k := K) γ f ∈ (I ⊓ (J ⊔ L)).map π :=
      evalLaurent_entry_mem_of_matrixHom_mem hz γ pq.1 pq.2
    have hf_I : evalLaurent (k := K) γ f ∈ I.map π := TwoSidedIdeal.map_mono π inf_le_left hf_mem
    have hf_JL : evalLaurent (k := K) γ f ∈ J.map π ⊔ L.map π := by
      rw [← TwoSidedIdeal.map_sup]
      exact TwoSidedIdeal.map_mono π inf_le_right hf_mem
    by_cases hγI : γ.baseVertex ∈ vertexTrace (I.map π)
    · obtain ⟨y, hyJ, w, hwL, hyw⟩ := TwoSidedIdeal.mem_sup.mp hf_JL
      have hmul : evalLaurent (k := K) γ f =
          vertex γ.baseVertex * y + vertex γ.baseVertex * w := by
        rw [← mul_add, hyw, vertex_mul_evalLaurent]
      rw [hmul]
      have h1 : vertex (k := K) γ.baseVertex * y ∈ I.map π ⊓ J.map π :=
        (TwoSidedIdeal.mem_inf _).mpr
          ⟨(I.map π).mul_mem_right _ _ hγI, (J.map π).mul_mem_left _ _ hyJ⟩
      have h2 : vertex (k := K) γ.baseVertex * w ∈ I.map π ⊓ L.map π :=
        (TwoSidedIdeal.mem_inf _).mpr
          ⟨(I.map π).mul_mem_right _ _ hγI, (L.map π).mul_mem_left _ _ hwL⟩
      exact (M.map π).add_mem (hmod_J h1) (hmod_L h2)
    · by_cases hγJ : γ.baseVertex ∈ vertexTrace (J.map π)
      · have h1 : evalLaurent (k := K) γ f ∈ I.map π ⊓ J.map π :=
          (TwoSidedIdeal.mem_inf _).mpr
            ⟨hf_I, by rw [← vertex_mul_evalLaurent]; exact (J.map π).mul_mem_right _ _ hγJ⟩
        exact hmod_J h1
      · by_cases hγL : γ.baseVertex ∈ vertexTrace (L.map π)
        · have h1 : evalLaurent (k := K) γ f ∈ I.map π ⊓ L.map π :=
            (TwoSidedIdeal.mem_inf _).mpr
              ⟨hf_I, by rw [← vertex_mul_evalLaurent]; exact (L.map π).mul_mem_right _ _ hγL⟩
          exact hmod_L h1
        · have hf_cI : f ∈ cycleIdeal (I.map π) γ := hf_I
          have hf_cJL : f ∈ cycleIdeal (J.map π) γ ⊔ cycleIdeal (L.map π) γ := by
            obtain ⟨y, hyJ, w, hwL, hyw⟩ := TwoSidedIdeal.mem_sup.mp hf_JL
            have hf_eq : f =
                noExitCycleRep K γ y (Finsupp.single (NoExitTargetPath.nil γ) 1)
                  (NoExitTargetPath.nil γ) +
                noExitCycleRep K γ w (Finsupp.single (NoExitTargetPath.nil γ) 1)
                  (NoExitTargetPath.nil γ) := by
              have hnil := noExitCycleRep_evalLaurent_nil' (k := K) γ f
              rw [← hnil, ← hyw, map_add, LinearMap.add_apply, add_apply]
            rw [hf_eq]
            exact Submodule.add_mem_sup
              (noExitCycleRep_entry_mem_cycleIdeal (hrow.hereditaryCompl _) hγJ hyJ _ _)
              (noExitCycleRep_entry_mem_cycleIdeal (hrow.hereditaryCompl _) hγL hwL _ _)
          have _ : IsDistribLattice (Ideal (LaurentPolynomial K)) :=
            isDistribLattice_ideal_laurentPolynomial K
          have hdist_le :
              cycleIdeal (I.map π) γ ⊓ (cycleIdeal (J.map π) γ ⊔ cycleIdeal (L.map π) γ) ≤
                (cycleIdeal (I.map π) γ ⊓ cycleIdeal (J.map π) γ) ⊔
                (cycleIdeal (I.map π) γ ⊓ cycleIdeal (L.map π) γ) :=
            IsDistribLattice.inf_sup_le
          have hf_dist := hdist_le (Submodule.mem_inf.mpr ⟨hf_cI, hf_cJL⟩)
          obtain ⟨f₁, hf₁, f₂, hf₂, hf_eq⟩ := Submodule.mem_sup.mp hf_dist
          rw [← hf_eq, evalLaurent_add]
          exact (M.map π).add_mem
            (hmod_J ((TwoSidedIdeal.mem_inf _).mpr (Submodule.mem_inf.mp hf₁)))
            (hmod_L ((TwoSidedIdeal.mem_inf _).mpr (Submodule.mem_inf.mp hf₂)))
  have hcomap := TwoSidedIdeal.comap_le_comap π hmap_le
  rw [TwoSidedIdeal.comap_map_eq_self_of_ker_le π hsurj hker_M] at hcomap
  have hle_comap : I ⊓ (J ⊔ L) ≤ ((I ⊓ (J ⊔ L)).map π).comap π := by
    rw [TwoSidedIdeal.comap_map_of_surjective π hsurj]
    exact le_sup_left
  exact hle_comap.trans hcomap

end IdealDistrib

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `WeightedRoseQuiver 1` is row-finite. -/
theorem isRowFinite_weightedRoseOne : IsRowFinite (WeightedRoseQuiver 1) :=
  fun v ↦ (isRegularVertex_weightedRoseQuiver (m := 1) Nat.one_pos v).2

/-- Concrete `[Nontrivial]` witness on `WeightedRoseQuiver 1` over `ℚ`: ideal multiplication is
commutative and the ideal lattice is distributive on a nontrivial Leavitt path algebra. -/
theorem witness_weightedRoseOne_rat :
    Nontrivial (RowFiniteLeavittPathAlgebra ℚ (WeightedRoseQuiver 1)) ∧
    (∀ I J : TwoSidedIdeal (RowFiniteLeavittPathAlgebra ℚ (WeightedRoseQuiver 1)),
      I * J = J * I) ∧
    IsDistribLattice (TwoSidedIdeal (RowFiniteLeavittPathAlgebra ℚ (WeightedRoseQuiver 1))) :=
  ⟨⟨⟨vertex .base, 0, vertex_ne_zero (k := ℚ) (WeightedRoseQuiver.base : WeightedRoseQuiver 1)⟩⟩,
   twoSidedIdeal_mul_comm isRowFinite_weightedRoseOne,
   isDistribLattice_twoSidedIdeal isRowFinite_weightedRoseOne⟩

/-- Concrete `[Nontrivial]` witness on `DisjointTwoLoopsQuiver` over `ℚ`: ideal multiplication is
commutative and the ideal lattice is distributive on a two-component Leavitt path algebra with
nontrivial proper ideals. -/
theorem witness_disjointTwoLoops_rat :
    Nontrivial (RowFiniteLeavittPathAlgebra ℚ DisjointTwoLoopsQuiver) ∧
    (∀ I J : TwoSidedIdeal (RowFiniteLeavittPathAlgebra ℚ DisjointTwoLoopsQuiver),
      I * J = J * I) ∧
    IsDistribLattice (TwoSidedIdeal (RowFiniteLeavittPathAlgebra ℚ DisjointTwoLoopsQuiver)) :=
  let u₀ : DisjointTwoLoopsQuiver := false
  ⟨⟨⟨vertex (V := DisjointTwoLoopsQuiver) u₀, 0,
      vertex_ne_zero (k := ℚ) (V := DisjointTwoLoopsQuiver) u₀⟩⟩,
   twoSidedIdeal_mul_comm isRowFinite_disjointTwoLoopsQuiver,
   isDistribLattice_twoSidedIdeal isRowFinite_disjointTwoLoopsQuiver⟩

end Witnesses

end RowFiniteLeavittPathAlgebra

end Quiver
