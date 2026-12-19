module
public import EFL13.M65Core
public import EFL13.LiteralRows
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL65
open EFL68

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace EflAux0352
def reflectionModels : Vector Model 160 := #v[
  ⟨five {0,6,12} {0,3,8} {1,3,12} {8,10,12} {0,1,4,10}, .reflection (five 12 3 2 7 1)⟩,
  ⟨five {3,8,12} {0,6,7} {1,7,8} {4,6,8} {0,1,3,4}, .reflection (five 11 0 2 12 4)⟩,
  ⟨five {4,7,10} {0,4,8} {1,7,8} {6,8,10} {0,1,5,6}, .reflection (five 1 8 2 3 6)⟩,
  ⟨five {4,10,11} {1,6,11} {1,5,10} {4,5,6} {0,1,3,4}, .reflection (five 8 12 2 10 4)⟩,
  ⟨five {0,5,8} {1,5,10} {1,8,11} {4,10,11} {0,1,3,4}, .reflection (five 0 2 9 8 4)⟩,
  ⟨five {2,4,6} {0,6,12} {1,2,8} {3,8,12} {0,1,3,4}, .reflection (five 8 12 3 11 4)⟩,
  ⟨five {0,3,8} {1,5,9} {2,5,10} {2,3,9} {1,3,7,10}, .reflection (five 3 10 7 5 4)⟩,
  ⟨five {0,5,9} {1,6,11} {2,7,11} {6,7,8} {1,2,8,9}, .reflection (five 5 12 9 1 10)⟩,
  ⟨five {0,4,9} {1,6,10} {4,6,8} {4,10,11} {1,5,8,11}, .reflection (five 0 7 12 8 6)⟩,
  ⟨five {0,9,11} {0,1,12} {0,3,8} {0,2,4} {1,4,8,11}, .reflection (five 9 0 3 4 12)⟩,
  ⟨five {3,5,7} {0,1,12} {0,7,10} {0,3,6} {1,2,6,7}, .reflection (five 10 0 7 6 8)⟩,
  ⟨five {6,7,8} {0,1,2} {0,4,9} {0,3,6} {1,3,8,9}, .reflection (five 1 2 0 6 4)⟩,
  ⟨five {6,8,10} {0,1,2} {0,3,6} {0,5,10} {1,3,5,7}, .reflection (five 3 2 6 10 8)⟩,
  ⟨five {4,5,11} {8,10,12} {0,11,12} {0,4,8} {1,4,9,12}, .reflection (five 9 7 11 8 0)⟩,
  ⟨five {1,6,11} {4,9,12} {0,9,11} {0,2,4} {1,2,8,9}, .reflection (five 12 8 9 4 10)⟩,
  ⟨five {1,3,5} {1,4,11} {0,5,9} {0,2,11} {1,2,8,9}, .reflection (five 6 2 5 0 10)⟩,
  ⟨five {8,9,10} {1,4,7} {0,9,11} {0,2,4} {1,2,10,11}, .reflection (five 5 8 9 4 12)⟩,
  ⟨five {4,7,12} {4,5,6} {0,6,12} {0,4,8} {1,3,6,8}, .reflection (five 11 10 12 8 9)⟩,
  ⟨five {3,6,9} {1,5,9} {0,3,10} {0,9,11} {1,7,10,11}, .reflection (five 12 10 0 9 8)⟩,
  ⟨five {2,9,12} {2,6,11} {0,9,11} {0,6,7} {1,7,10,11}, .reflection (five 11 4 9 0 8)⟩,
  ⟨five {3,4,10} {1,2,3} {0,5,10} {0,2,11} {1,5,8,11}, .reflection (five 7 4 10 0 6)⟩,
  ⟨five {3,4,10} {4,6,8} {0,5,8} {0,3,6} {1,3,5,12}, .reflection (five 7 12 0 6 4)⟩,
  ⟨five {1,2,3} {3,7,11} {0,7,10} {0,11,12} {1,8,10,12}, .reflection (five 4 1 7 11 9)⟩,
  ⟨five {0,5,9} {3,5,7} {0,3,8} {0,6,7} {1,6,8,12}, .reflection (five 5 10 3 0 7)⟩,
  ⟨five {6,8,10} {0,4,8} {3,4,10} {0,3,6} {1,3,9,11}, .reflection (five 3 8 7 6 12)⟩,
  ⟨five {10,11,12} {0,7,10} {3,7,12} {0,2,11} {1,2,3,4}, .reflection (five 9 7 6 0 5)⟩,
  ⟨five {0,1,12} {6,8,10} {3,6,11} {4,10,11} {3,4,8,9}, .reflection (five 0 3 9 8 12)⟩,
  ⟨five {0,5,9} {1,4,7} {1,10,12} {1,6,9} {3,4,9,10}, .reflection (five 5 8 11 2 0)⟩,
  ⟨five {0,5,9} {1,8,11} {1,2,3} {1,4,7} {3,4,9,11}, .reflection (five 5 9 4 8 7)⟩,
  ⟨five {0,1,7} {1,3,5} {1,6,11} {1,4,9} {5,6,9,10}, .reflection (five 1 6 12 5 2)⟩,
  ⟨five {0,6,12} {1,8,11} {1,5,9} {1,10,12} {7,8,9,10}, .reflection (five 12 9 10 11 4)⟩,
  ⟨five {0,2,4} {5,7,9} {1,3,5} {1,4,9} {4,5,10,12}, .reflection (five 4 1 6 5 9)⟩,
  ⟨five {0,2,11} {3,7,11} {1,8,11} {1,3,5} {4,5,10,11}, .reflection (five 0 1 9 6 2)⟩,
  ⟨five {0,3,6} {4,5,11} {1,4,7} {1,5,9} {3,4,9,10}, .reflection (five 6 9 8 10 0)⟩,
  ⟨five {0,4,9} {5,6,7} {1,8,11} {1,6,9} {5,8,9,12}, .reflection (five 0 12 9 2 4)⟩,
  ⟨five {0,3,8} {4,5,6} {1,2,3} {1,4,9} {3,5,9,12}, .reflection (five 3 10 4 5 8)⟩,
  ⟨five {0,5,10} {2,9,12} {1,4,7} {1,3,12} {3,4,9,10}, .reflection (five 10 11 8 2 0)⟩,
  ⟨five {0,1,12} {6,7,8} {1,8,11} {1,6,9} {2,3,8,9}, .reflection (five 0 1 9 2 11)⟩,
  ⟨five {0,1,12} {2,5,10} {1,4,9} {1,2,3} {3,5,9,11}, .reflection (five 0 7 5 4 1)⟩,
  ⟨five {0,6,7} {3,9,10} {1,6,10} {1,3,12} {4,5,10,12}, .reflection (five 0 6 7 2 9)⟩,
  ⟨five {0,5,8} {3,9,10} {1,7,8} {1,10,12} {3,7,11,12}, .reflection (five 0 6 2 11 10)⟩,
  ⟨five {0,6,12} {3,4,10} {1,4,11} {1,10,12} {2,8,11,12}, .reflection (five 12 7 2 11 10)⟩,
  ⟨five {0,6,12} {3,7,11} {1,4,7} {1,3,5} {4,5,10,12}, .reflection (five 12 1 8 6 9)⟩,
  ⟨five {0,1,7} {3,6,9} {1,3,5} {1,4,9} {4,5,10,11}, .reflection (five 1 12 6 5 2)⟩,
  ⟨five {0,2,4} {4,7,10} {1,10,12} {1,4,9} {3,6,9,12}, .reflection (five 4 1 11 5 2)⟩,
  ⟨five {0,3,6} {3,4,10} {1,4,7} {1,5,10} {5,7,9,11}, .reflection (five 6 7 8 2 3)⟩,
  ⟨five {0,6,7} {0,2,4} {1,6,9} {1,2,8} {2,3,5,6}, .reflection (five 0 4 2 3 8)⟩,
  ⟨five {0,3,8} {0,7,10} {1,6,11} {1,5,10} {6,8,10,12}, .reflection (five 3 7 12 2 5)⟩,
  ⟨five {0,2,4} {0,6,7} {1,8,11} {1,3,12} {2,3,7,8}, .reflection (five 4 0 9 2 10)⟩,
  ⟨five {0,1,12} {0,4,8} {1,2,3} {1,4,9} {3,4,10,11}, .reflection (five 0 8 4 5 1)⟩,
  ⟨five {0,1,7} {0,5,8} {1,4,9} {1,6,11} {2,5,6,9}, .reflection (five 1 0 5 12 11)⟩,
  ⟨five {0,3,10} {0,6,12} {1,8,11} {1,10,12} {5,8,9,12}, .reflection (five 0 12 9 11 4)⟩,
  ⟨five {0,5,9} {0,6,7} {1,6,11} {1,5,10} {3,6,10,12}, .reflection (five 5 0 12 2 9)⟩,
  ⟨five {0,11,12} {0,4,9} {1,5,10} {1,8,11} {5,6,8,9}, .reflection (five 11 0 2 9 1)⟩,
  ⟨five {0,7,10} {0,1,12} {1,8,11} {1,5,10} {3,5,6,8}, .reflection (five 7 0 9 2 11)⟩,
  ⟨five {0,2,4} {0,6,12} {1,2,8} {1,3,12} {3,5,8,10}, .reflection (five 4 12 3 2 0)⟩,
  ⟨five {0,11,12} {0,1,7} {0,3,8} {1,8,11} {4,5,8,9}, .reflection (five 11 1 3 9 0)⟩,
  ⟨five {0,9,11} {0,1,7} {0,5,8} {1,4,11} {3,4,8,12}, .reflection (five 9 1 0 2 7)⟩,
  ⟨five {2,7,11} {0,2,4} {1,2,8} {0,1,7} {2,3,6,12}, .reflection (five 9 4 3 1 5)⟩,
  ⟨five {2,5,8} {0,6,12} {1,10,12} {0,1,2} {3,4,8,12}, .reflection (five 10 12 11 2 7)⟩,
  ⟨five {2,7,11} {0,3,6} {1,4,9} {0,1,7} {2,3,4,5}, .reflection (five 9 6 5 1 7)⟩,
  ⟨five {5,6,12} {0,1,7} {0,5,9} {1,6,9} {3,4,8,9}, .reflection (five 11 1 5 2 12)⟩,
  ⟨five {3,7,11} {0,1,2} {0,11,12} {1,3,5} {4,5,10,12}, .reflection (five 1 2 11 6 9)⟩,
  ⟨five {3,8,12} {0,5,9} {0,1,12} {1,3,5} {4,5,10,11}, .reflection (five 11 5 0 6 2)⟩,
  ⟨five {2,5,12} {0,3,6} {0,1,12} {1,2,8} {6,7,8,9}, .reflection (five 4 6 0 3 2)⟩,
  ⟨five {2,9,12} {0,9,11} {0,1,2} {1,5,9} {4,5,7,8}, .reflection (five 11 9 2 10 12)⟩,
  ⟨five {2,5,12} {0,11,12} {0,1,2} {1,6,11} {6,7,9,10}, .reflection (five 4 11 2 12 3)⟩,
  ⟨five {4,9,12} {0,9,11} {1,4,11} {0,1,12} {2,3,8,10}, .reflection (five 8 9 2 0 5)⟩,
  ⟨five {0,1,7} {4,9,12} {3,6,9} {9,10,11} {5,6,11,12}, .reflection (five 1 8 12 7 4)⟩,
  ⟨five {0,1,7} {3,8,12} {6,9,12} {4,6,8} {4,5,10,12}, .reflection (five 1 11 5 12 9)⟩,
  ⟨five {0,1,7} {6,9,12} {3,4,10} {3,8,12} {8,9,10,11}, .reflection (five 1 5 7 11 6)⟩,
  ⟨five {0,1,2} {4,7,10} {3,7,12} {3,4,5} {5,6,11,12}, .reflection (five 2 1 6 8 4)⟩,
  ⟨five {0,4,8} {1,4,9} {2,6,11} {4,5,6} {3,4,10,11}, .reflection (five 8 5 4 10 1)⟩,
  ⟨five {0,6,12} {1,3,5} {2,6,11} {4,5,11} {5,6,8,9}, .reflection (five 12 6 4 9 1)⟩,
  ⟨five {0,6,7} {1,5,9} {3,8,12} {2,5,12} {5,7,8,10}, .reflection (five 0 10 11 4 2)⟩,
  ⟨five {0,6,7} {1,7,8} {5,11,12} {9,10,11} {2,7,10,12}, .reflection (five 0 2 10 7 9)⟩,
  ⟨five {0,5,8} {1,4,11} {2,6,10} {6,9,12} {4,5,10,12}, .reflection (five 0 2 12 5 9)⟩,
  ⟨five {0,5,8} {1,4,11} {5,7,9} {3,4,5} {2,4,7,12}, .reflection (five 0 2 1 8 6)⟩,
  ⟨five {0,2,11} {1,5,9} {2,6,10} {2,3,4} {3,6,9,12}, .reflection (five 0 10 12 6 2)⟩,
  ⟨five {0,9,11} {1,4,9} {3,9,10} {7,8,9} {2,5,7,10}, .reflection (five 9 5 6 3 12)⟩,
  ⟨five {0,11,12} {1,2,8} {3,4,5} {3,8,11} {5,7,8,10}, .reflection (five 11 3 8 6 2)⟩,
  ⟨five {0,5,9} {1,2,8} {2,3,4} {4,5,6} {2,6,7,11}, .reflection (five 5 3 6 10 0)⟩,
  ⟨five {0,6,12} {1,2,3} {7,9,11} {4,7,12} {3,4,10,11}, .reflection (five 12 4 5 11 1)⟩,
  ⟨five {0,6,12} {1,2,8} {2,7,11} {2,4,6} {3,4,10,11}, .reflection (five 12 3 9 8 1)⟩,
  ⟨five {0,2,4} {1,4,11} {3,8,12} {4,9,12} {3,5,7,9}, .reflection (five 4 2 11 8 12)⟩,
  ⟨five {0,6,7} {1,3,12} {7,8,9} {4,9,12} {2,4,8,10}, .reflection (five 0 2 3 8 12)⟩,
  ⟨five {0,1,12} {1,2,3} {5,8,11} {3,5,7} {3,4,9,11}, .reflection (five 0 4 3 10 7)⟩,
  ⟨five {0,1,2} {1,6,11} {8,10,12} {4,7,12} {5,6,7,8}, .reflection (five 2 12 7 11 0)⟩,
  ⟨five {0,1,7} {1,6,10} {3,6,11} {4,6,8} {4,5,11,12}, .reflection (five 1 7 9 12 3)⟩,
  ⟨five {0,1,2} {1,10,12} {3,7,11} {3,4,10} {4,5,7,8}, .reflection (five 2 11 1 7 12)⟩,
  ⟨five {0,5,9} {1,4,7} {1,5,10} {3,5,7} {2,5,8,11}, .reflection (five 5 8 2 10 0)⟩,
  ⟨five {0,3,6} {1,4,7} {1,10,12} {2,7,10} {5,6,9,10}, .reflection (five 6 8 11 4 2)⟩,
  ⟨five {0,11,12} {1,4,7} {1,6,10} {3,7,12} {2,6,8,12}, .reflection (five 11 8 7 6 1)⟩,
  ⟨five {0,7,10} {1,2,3} {1,8,11} {2,9,12} {6,7,11,12}, .reflection (five 7 4 9 11 5)⟩,
  ⟨five {0,3,10} {1,2,3} {1,4,7} {3,5,7} {7,8,11,12}, .reflection (five 0 4 8 10 6)⟩,
  ⟨five {0,11,12} {1,4,11} {1,3,5} {9,10,11} {2,3,8,10}, .reflection (five 11 2 6 7 5)⟩,
  ⟨five {0,4,9} {1,6,10} {1,2,8} {8,9,10} {3,7,8,12}, .reflection (five 0 7 3 5 2)⟩,
  ⟨five {0,5,9} {1,6,10} {1,2,8} {5,6,7} {7,8,11,12}, .reflection (five 5 7 3 12 6)⟩,
  ⟨five {0,5,8} {1,10,12} {1,6,9} {8,9,10} {2,4,8,11}, .reflection (five 0 11 2 5 6)⟩,
  ⟨five {0,3,6} {1,5,10} {1,4,7} {2,7,10} {2,3,11,12}, .reflection (five 6 2 8 4 1)⟩,
  ⟨five {0,6,7} {1,2,3} {1,7,8} {2,7,11} {9,10,11,12}, .reflection (five 0 4 2 9 8)⟩,
  ⟨five {0,1,12} {1,3,5} {1,4,9} {4,5,6} {2,6,10,11}, .reflection (five 0 6 5 10 8)⟩,
  ⟨five {0,6,7} {1,4,9} {4,5,11} {1,6,11} {2,4,10,12}, .reflection (five 0 5 9 12 1)⟩,
  ⟨five {0,6,7} {1,3,5} {10,11,12} {1,6,11} {3,4,8,12}, .reflection (five 0 6 9 12 7)⟩,
  ⟨five {0,3,6} {1,10,12} {1,6,9} {8,9,10} {4,5,7,8}, .reflection (five 6 11 2 5 12)⟩,
  ⟨five {0,1,2} {0,7,10} {1,8,11} {6,8,10} {3,4,8,9}, .reflection (five 2 7 9 3 12)⟩,
  ⟨five {0,1,12} {0,3,8} {1,4,9} {3,7,11} {4,5,10,11}, .reflection (five 0 3 5 1 2)⟩,
  ⟨five {0,1,12} {0,7,10} {1,7,8} {2,7,11} {2,5,6,9}, .reflection (five 0 7 2 9 11)⟩,
  ⟨five {0,1,2} {0,5,10} {1,6,11} {9,10,11} {4,7,9,12}, .reflection (five 2 10 12 7 3)⟩,
  ⟨five {0,9,11} {0,1,12} {2,4,6} {1,6,11} {3,4,7,8}, .reflection (five 9 0 8 12 11)⟩,
  ⟨five {0,9,11} {0,1,7} {0,5,8} {1,5,9} {2,3,6,12}, .reflection (five 9 1 0 10 5)⟩,
  ⟨five {3,7,11} {0,1,12} {0,3,8} {1,8,11} {2,4,9,10}, .reflection (five 1 0 3 9 6)⟩,
  ⟨five {0,1,2} {4,8,12} {3,9,10} {4,7,10} {3,4,5,6}, .reflection (five 2 3 6 1 9)⟩,
  ⟨five {0,1,12} {3,7,11} {2,5,8} {2,6,10} {3,4,5,6}, .reflection (five 0 1 10 12 9)⟩,
  ⟨five {0,1,7} {5,6,12} {4,5,11} {2,5,8} {3,4,8,9}, .reflection (five 1 11 9 10 12)⟩,
  ⟨five {0,1,12} {3,7,11} {4,6,8} {4,5,11} {5,6,9,10}, .reflection (five 0 1 12 9 2)⟩,
  ⟨five {0,1,2} {3,6,11} {6,8,10} {9,10,11} {5,7,10,12}, .reflection (five 2 9 3 7 4)⟩,
  ⟨five {0,1,12} {3,5,7} {4,7,10} {2,3,9} {2,6,10,11}, .reflection (five 0 10 1 5 8)⟩,
  ⟨five {0,1,7} {2,8,9} {3,6,9} {3,8,11} {4,5,10,11}, .reflection (five 1 4 12 6 2)⟩,
  ⟨five {0,3,8} {1,7,8} {2,6,11} {9,10,11} {2,5,9,12}, .reflection (five 3 2 4 7 1)⟩,
  ⟨five {0,4,8} {1,8,11} {2,5,8} {8,9,10} {3,7,8,12}, .reflection (five 8 9 10 5 2)⟩,
  ⟨five {0,2,4} {1,5,9} {9,10,11} {6,9,12} {3,4,8,9}, .reflection (five 4 10 7 5 12)⟩,
  ⟨five {0,5,9} {1,5,10} {4,8,12} {3,8,11} {5,6,7,8}, .reflection (five 5 2 3 6 0)⟩,
  ⟨five {0,9,11} {1,6,10} {2,3,4} {4,7,12} {4,5,9,10}, .reflection (five 9 7 6 11 1)⟩,
  ⟨five {0,3,6} {1,4,9} {5,11,12} {2,7,10} {3,4,10,11}, .reflection (five 6 5 10 4 1)⟩,
  ⟨five {0,6,7} {1,3,12} {4,8,12} {2,7,12} {9,10,11,12}, .reflection (five 0 2 3 1 8)⟩,
  ⟨five {0,2,4} {1,6,10} {3,5,7} {2,7,12} {7,8,10,11}, .reflection (five 4 7 10 1 5)⟩,
  ⟨five {0,6,12} {1,8,11} {9,10,11} {2,5,12} {2,3,7,11}, .reflection (five 12 9 7 4 5)⟩,
  ⟨five {0,2,4} {1,5,9} {3,7,12} {4,6,8} {5,7,8,10}, .reflection (five 4 10 6 12 2)⟩,
  ⟨five {0,5,9} {1,6,9} {8,10,12} {2,9,12} {3,7,11,12}, .reflection (five 5 2 7 11 10)⟩,
  ⟨five {0,4,8} {1,7,8} {9,10,11} {3,8,12} {5,6,11,12}, .reflection (five 8 2 7 11 4)⟩,
  ⟨five {0,3,6} {1,6,11} {6,8,10} {4,5,6} {2,5,9,12}, .reflection (five 6 12 3 10 1)⟩,
  ⟨five {0,2,11} {1,3,5} {4,7,12} {2,5,12} {6,8,10,12}, .reflection (five 0 6 11 4 5)⟩,
  ⟨five {0,4,8} {1,5,9} {2,7,10} {5,8,11} {6,7,11,12}, .reflection (five 8 10 4 3 5)⟩,
  ⟨five {0,3,10} {1,4,7} {7,9,11} {3,5,7} {2,5,8,12}, .reflection (five 0 8 5 10 7)⟩,
  ⟨five {0,2,11} {1,6,10} {2,3,4} {3,6,9} {3,7,8,12}, .reflection (five 0 7 6 12 2)⟩,
  ⟨five {0,3,6} {1,8,11} {3,5,7} {4,8,12} {2,4,7,9}, .reflection (five 6 9 10 3 11)⟩,
  ⟨five {0,5,9} {1,7,8} {9,10,11} {3,8,11} {2,4,6,8}, .reflection (five 5 2 7 6 10)⟩,
  ⟨five {0,3,10} {1,2,8} {4,10,11} {7,9,11} {5,8,9,12}, .reflection (five 0 3 8 5 4)⟩,
  ⟨five {0,11,12} {1,7,8} {8,10,12} {2,5,8} {3,4,5,6}, .reflection (five 11 2 7 10 9)⟩,
  ⟨five {0,5,8} {1,4,9} {6,8,10} {2,4,6} {2,3,11,12}, .reflection (five 0 5 3 8 1)⟩,
  ⟨five {0,5,9} {1,3,5} {5,11,12} {4,7,12} {2,4,8,10}, .reflection (five 5 6 10 11 12)⟩,
  ⟨five {0,5,9} {1,7,8} {2,6,11} {5,6,7} {2,4,10,12}, .reflection (five 5 2 4 12 1)⟩,
  ⟨five {0,1,2} {1,5,9} {3,4,5} {3,6,11} {7,8,10,11}, .reflection (five 2 10 8 9 5)⟩,
  ⟨five {0,5,9} {1,4,7} {1,2,8} {2,7,11} {3,5,10,12}, .reflection (five 5 8 3 9 2)⟩,
  ⟨five {0,4,8} {1,6,10} {1,4,9} {4,5,6} {2,3,11,12}, .reflection (five 8 7 5 10 1)⟩,
  ⟨five {0,11,12} {1,3,5} {1,6,9} {3,6,11} {2,4,8,10}, .reflection (five 11 6 2 9 12)⟩,
  ⟨five {0,1,2} {0,5,8} {1,4,7} {7,8,9} {3,6,10,12}, .reflection (five 2 0 8 3 9)⟩,
  ⟨five {0,1,12} {3,9,10} {2,6,10} {4,10,11} {5,7,8,10}, .reflection (five 0 6 12 8 2)⟩,
  ⟨five {0,1,7} {3,4,5} {2,6,11} {2,9,12} {2,3,8,10}, .reflection (five 1 8 4 11 5)⟩,
  ⟨five {0,1,12} {2,6,10} {4,5,11} {7,8,9} {3,6,8,11}, .reflection (five 0 12 9 3 1)⟩,
  ⟨five {0,1,12} {5,7,9} {3,4,10} {8,9,10} {2,6,10,11}, .reflection (five 0 1 7 5 8)⟩,
  ⟨five {0,1,2} {6,8,10} {4,7,10} {9,10,11} {3,5,9,12}, .reflection (five 2 3 1 7 8)⟩,
  ⟨five {0,1,7} {8,10,12} {4,10,11} {3,8,11} {2,5,6,9}, .reflection (five 1 7 8 6 11)⟩,
  ⟨five {0,2,11} {1,2,3} {4,8,12} {5,6,7} {7,9,10,12}, .reflection (five 0 4 3 12 6)⟩,
  ⟨five {0,6,12} {1,3,12} {2,7,10} {7,9,11} {4,5,8,9}, .reflection (five 12 2 4 5 0)⟩,
  ⟨five {0,5,8} {1,5,10} {3,4,5} {2,9,12} {6,7,11,12}, .reflection (five 0 2 8 11 5)⟩,
  ⟨five {0,3,10} {1,3,12} {2,3,4} {3,5,7} {6,8,9,11}, .reflection (five 0 2 6 10 4)⟩,
  ⟨five {0,6,12} {1,5,10} {4,7,10} {10,11,12} {2,3,8,9}, .reflection (five 12 2 1 9 11)⟩,
  ⟨five {0,2,4} {1,6,9} {3,4,5} {5,6,12} {7,8,10,11}, .reflection (five 4 2 8 11 5)⟩,
]

end EflAux0352
open EflAux0352 (reflectionModels)
private theorem reflections_good : ∀ i : Fin 160, reflectionModels[i].Good := by
  decide +kernel

namespace EflAux0352
def literalModels : Vector Model 7 := #v[
  ⟨EFL65Literal.anchors0, .literal EFL65Literal.rows0⟩,
  ⟨EFL65Literal.anchors1, .literal EFL65Literal.rows1⟩,
  ⟨EFL65Literal.anchors2, .literal EFL65Literal.rows2⟩,
  ⟨EFL65Literal.anchors3, .literal EFL65Literal.rows3⟩,
  ⟨EFL65Literal.anchors4, .literal EFL65Literal.rows4⟩,
  ⟨EFL65Literal.anchors5, .literal EFL65Literal.rows5⟩,
  ⟨EFL65Literal.anchors6, .literal EFL65Literal.rows6⟩,
]

end EflAux0352
open EflAux0352 (literalModels)
private theorem literals_geometry : ∀ i : Fin 7,
    Sized literalModels[i].lines ∧ LinearAnchors literalModels[i].lines := by
  decide +kernel

private theorem literals_good (i : Fin 7) : literalModels[i].Good := by
  have geom := literals_geometry i
  refine ⟨geom.1,geom.2,?_⟩
  fin_cases i
  · exact EFL65Literal.good0
  · exact EFL65Literal.good1
  · exact EFL65Literal.good2
  · exact EFL65Literal.good3
  · exact EFL65Literal.good4
  · exact EFL65Literal.good5
  · exact EFL65Literal.good6

namespace EflAux0352
def base (i : Fin 167) : Model :=
  if h : i.val < 160 then reflectionModels[i.val]'h
  else literalModels[i.val - 160]'(by omega)

end EflAux0352
open EflAux0352 (base)
private theorem base_good (i : Fin 167) : (base i).Good := by
  unfold base
  split
  · rename_i small
    exact reflections_good ⟨i.val,small⟩
  · exact literals_good ⟨i.val - 160,by omega⟩

namespace EflAux0352
def orders : Vector (Anchor → Anchor) 24 := #v[
  five 0 1 2 3 4,
  five 0 1 3 2 4,
  five 0 2 1 3 4,
  five 0 2 3 1 4,
  five 0 3 1 2 4,
  five 0 3 2 1 4,
  five 1 0 2 3 4,
  five 1 0 3 2 4,
  five 1 2 0 3 4,
  five 1 2 3 0 4,
  five 1 3 0 2 4,
  five 1 3 2 0 4,
  five 2 0 1 3 4,
  five 2 0 3 1 4,
  five 2 1 0 3 4,
  five 2 1 3 0 4,
  five 2 3 0 1 4,
  five 2 3 1 0 4,
  five 3 0 1 2 4,
  five 3 0 2 1 4,
  five 3 1 0 2 4,
  five 3 1 2 0 4,
  five 3 2 0 1 4,
  five 3 2 1 0 4,
]

end EflAux0352
open EflAux0352 (orders)
private theorem order_good : ∀ i : Fin 24,
    Function.Injective orders[i] ∧ Function.Surjective orders[i] ∧
    (∀ j, anchorSize (orders[i] j) = anchorSize j) := by
  decide +kernel

abbrev Choice := Fin 167 × Fin 24
def choose (r : Choice) : Model := (base r.1).reorder orders[r.2]

theorem choose_good (r : Choice) : (choose r).Good := by
  obtain ⟨inj,onto,size⟩ := order_good r.2
  exact (base_good r.1).reorder inj onto size

def observedChoice (r : Choice) := observedFast (choose r).lines

end EFL65
