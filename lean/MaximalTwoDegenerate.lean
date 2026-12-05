import OMAStatements.S_arxiv_2007_06066
import MaximalTwoDegenerate_core

/-!
# Maximal 2-Degenerate Delta in {3, 4} Theorem for OMA Statement S_arxiv_2007_06066

Unconditionally proves that every maximal 2-degenerate graph on `Fin n` (`n >= 2`,
`G.edgeFinset.card = 2 * n - 3`) with `G.maxDegree in {3, 4}` satisfies `linearArboricity G = 2`,
and every such graph with `G.maxDegree <= 4` satisfies `I1`.
-/

namespace Arxiv200706066Maximal

open OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066MaxCore

theorem maximal_two_degenerate_la_eq_two :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) →
      G.edgeFinset.card = 2 * n - 3 → linearArboricity G = 2 := by
  intro n G _ hn hdeg hmem hmaxE
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  have hn' : 2 ≤ Fintype.card (Fin n) := by simp [hn]
  have hmaxE' : G.edgeFinset.card = 2 * Fintype.card (Fin n) - 3 := by simp [hmaxE]
  obtain ⟨c, hc⟩ := maximal_two_deg_hasTwoLF_V G hdeg hle4 hn' hmaxE'
  exact la_eq_two_of_coloringV G hge3 c hc

theorem maximal_two_degenerate_I1 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → IsDegenerate G 2 → G.maxDegree ≤ 4 →
      G.edgeFinset.card = 2 * n - 3 →
      ∀ v : Fin n, G.degree v = 2 →
      ∀ u1 u2 : Fin n, G.Adj v u1 → G.Adj v u2 → u1 ≠ u2 →
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c ∧ c s(v, u1) ≠ c s(v, u2) := by
  intro n G _ hn hdeg hmax hmaxE v hv u1 u2 h1 h2 hne
  have hn' : 2 ≤ Fintype.card (Fin n) := by simp [hn]
  have hmaxE' : G.edgeFinset.card = 2 * Fintype.card (Fin n) - 3 := by simp [hmaxE]
  exact maximal_two_deg_I1_V G hdeg hmax hn' hmaxE' v hv u1 u2 h1 h2 hne

end Arxiv200706066Maximal
