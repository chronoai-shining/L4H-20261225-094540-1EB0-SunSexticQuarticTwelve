import SunTwelveLocal
import TwelveFinite00
import TwelveFinite01
import TwelveFinite02
import TwelveFinite03
import TwelveFinite04
import TwelveFinite05
import TwelveFinite06
import TwelveFinite07
import TwelveFinite08
import TwelveFinite09
import TwelveFinite10
import TwelveFinite11

namespace SunTwelveFinite

theorem all_cases {a b m : ℕ} (h : (a, b, m) ∈ SunTwelve.triples)
    (n : ℕ) (hn : n ≤ 1000000) (t : ℕ) : Represents a b m (n * t ^ 12) := by
  simp only [SunTwelve.triples, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · exact scale (case0 n hn) t
  · exact scale (case1 n hn) t
  · exact scale (case2 n hn) t
  · exact scale (case3 n hn) t
  · exact scale (case4 n hn) t
  · exact scale (case5 n hn) t
  · exact scale (case6 n hn) t
  · exact scale (case7 n hn) t
  · exact scale (case8 n hn) t
  · exact scale (case9 n hn) t
  · exact scale (case10 n hn) t
  · exact scale (case11 n hn) t

#print axioms all_cases

end SunTwelveFinite
