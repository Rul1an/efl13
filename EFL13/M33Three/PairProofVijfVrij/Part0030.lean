module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0015
public import EFL13.M33Three.PairProofVijfVrij.Part0016
public import EFL13.M33Three.PairProofVijfVrij.Part0018
public import EFL13.M33Three.PairProofVijfVrij.Part0019
public import EFL13.M33Three.PairProofVijfVrij.Part0020
public import EFL13.M33Three.PairProofVijfVrij.Part0029
public import EFL13.M33Three.WordsVijfVrij.Part0015
public import EFL13.M33Three.WordsVijfVrij.Part0016
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1920 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3076, 4612]
theorem n1920 : Done ms1920 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1920
def ms1921 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3076, 4616]
theorem n1921 : Done ms1921 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1921
def ms1922 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3076, 4640]
theorem n1922 : Done ms1922 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1922
def ms1923 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3076]
theorem n1923 : Done ms1923 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543021 (by decide +kernel) n1215
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1920
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1921
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1921
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1922
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1922
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1922
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1922
def ms1924 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3104, 4640, 68]
theorem n1924 : Done ms1924 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1924
def ms1925 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3104, 4640, 580]
theorem n1925 : Done ms1925 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1925
def ms1926 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3104, 4640]
theorem n1926 : Done ms1926 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1924
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1925
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1925
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1925
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n1925
def ms1927 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3104, 4672]
theorem n1927 : Done ms1927 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1927
def ms1928 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3104]
theorem n1928 : Done ms1928 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1305
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1922
  · exact Done.rename 0xbc9a876542310 (by decide +kernel) n1922
  · exact Done.rename 0xbc9a876524310 (by decide +kernel) n1922
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1926
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1927
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1927
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1927
def ms1929 : List Nat := [31, 480, 1537, 6145, 2562, 5122]
theorem n1929 : Done ms1929 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1919
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1923
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1923
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1923
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1928
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1928
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1928
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1928
def ms1930 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3072]
theorem n1930 : Done ms1930 := by
  apply Done.branch 9 12 [4608, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543120 (by decide +kernel) n984
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1216
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1216
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1308
  · exact Done.rename 0xca9b875643210 (by decide +kernel) n1308
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1308
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1308
def ms1931 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3080, 528]
theorem n1931 : Done ms1931 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1931
def ms1932 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3080, 560]
theorem n1932 : Done ms1932 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1932
def ms1933 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3080, 4624]
theorem n1933 : Done ms1933 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1933
def ms1934 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3080]
theorem n1934 : Done ms1934 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784, 4624] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1931
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1932
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1932
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1932
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1932
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1933
def ms1935 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3104, 4616]
theorem n1935 : Done ms1935 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1935
def ms1936 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3104, 4640]
theorem n1936 : Done ms1936 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1936
def ms1937 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3104, 4672]
theorem n1937 : Done ms1937 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1937
def ms1938 : List Nat := [31, 480, 1537, 6145, 2562, 5124, 3104]
theorem n1938 : Done ms1938 := by
  apply Done.branch 9 12 [4608, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9bca876543210 (by decide +kernel) n1308
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1935
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1935
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1936
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1937
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1937
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1937
def ms1939 : List Nat := [31, 480, 1537, 6145, 2562, 5124]
theorem n1939 : Done ms1939 := by
  apply Done.branch 10 11 [3072, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1930
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1934
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1934
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1938
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1938
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1938
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1938
def ms1940 : List Nat := [31, 480, 1537, 6145, 2562, 5152, 3072]
theorem n1940 : Done ms1940 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n991
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1217
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1217
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1217
  · exact Done.rename 0xca9b875643210 (by decide +kernel) n1309
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1309
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1309
def ms1941 : List Nat := [31, 480, 1537, 6145, 2562, 5152, 3076, 4672]
theorem n1941 : Done ms1941 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1941
def ms1942 : List Nat := [31, 480, 1537, 6145, 2562, 5152, 3076]
theorem n1942 : Done ms1942 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9bca876543021 (by decide +kernel) n1217
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1922
  · exact Done.rename 0xa9bc876542130 (by decide +kernel) n1935
  · exact Done.rename 0xa9bc876524130 (by decide +kernel) n1935
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1941
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1941
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1941
def ms1943 : List Nat := [31, 480, 1537, 6145, 2562, 5152, 3136, 4672]
theorem n1943 : Done ms1943 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1943
def ms1944 : List Nat := [31, 480, 1537, 6145, 2562, 5152, 3136, 4736]
theorem n1944 : Done ms1944 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1944
def ms1945 : List Nat := [31, 480, 1537, 6145, 2562, 5152, 3136]
theorem n1945 : Done ms1945 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9bca875643210 (by decide +kernel) n1309
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1941
  · exact Done.rename 0xa9cb876542310 (by decide +kernel) n1941
  · exact Done.rename 0xa9cb876524310 (by decide +kernel) n1941
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1943
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1944
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1944
def ms1946 : List Nat := [31, 480, 1537, 6145, 2562, 5152]
theorem n1946 : Done ms1946 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1940
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1942
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1942
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1942
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1945
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1945
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1945
def ms1947 : List Nat := [31, 480, 1537, 6145, 2562]
theorem n1947 : Done ms1947 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543201 (by decide +kernel) n1226
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1929
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1939
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1939
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1939
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1946
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1946
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1946
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1946
def ms1948 : List Nat := [31, 480, 1537, 6145, 2592, 5152, 3072]
theorem n1948 : Done ms1948 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1001
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1223
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1223
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1223
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1223
  · exact Done.rename 0xca9b875643210 (by decide +kernel) n1313
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1313
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1313
def ms1949 : List Nat := [31, 480, 1537, 6145, 2592, 5152, 3074]
theorem n1949 : Done ms1949 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543201 (by decide +kernel) n1223
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1926
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1936
  · exact Done.rename 0xbca9876541320 (by decide +kernel) n1936
  · exact Done.rename 0xbca9876514320 (by decide +kernel) n1936
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1943
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1943
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1943
def ms1950 : List Nat := [31, 480, 1537, 6145, 2592, 5152, 3136, 4672]
theorem n1950 : Done ms1950 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1950
def ms1951 : List Nat := [31, 480, 1537, 6145, 2592, 5152, 3136, 4736]
theorem n1951 : Done ms1951 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1951
def ms1952 : List Nat := [31, 480, 1537, 6145, 2592, 5152, 3136]
theorem n1952 : Done ms1952 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9875643210 (by decide +kernel) n1313
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1943
  · exact Done.rename 0xbca9875643120 (by decide +kernel) n1943
  · exact Done.rename 0xbca9875641320 (by decide +kernel) n1943
  · exact Done.rename 0xbca9875614320 (by decide +kernel) n1943
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1950
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1951
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1951
def ms1953 : List Nat := [31, 480, 1537, 6145, 2592, 5152]
theorem n1953 : Done ms1953 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1948
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1949
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1949
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1949
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1949
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1952
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1952
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1952
def ms1954 : List Nat := [31, 480, 1537, 6145, 2592, 5184, 3072]
theorem n1954 : Done ms1954 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9875643210 (by decide +kernel) n1006
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1224
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1224
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1224
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1224
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1314
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1314
def ms1955 : List Nat := [31, 480, 1537, 6145, 2592, 5184, 3074]
theorem n1955 : Done ms1955 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9bca876543201 (by decide +kernel) n1224
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1927
  · exact Done.rename 0xbca9875643120 (by decide +kernel) n1937
  · exact Done.rename 0xbca9875641320 (by decide +kernel) n1937
  · exact Done.rename 0xbca9875614320 (by decide +kernel) n1937
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1944
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1944
def ms1956 : List Nat := [31, 480, 1537, 6145, 2592, 5184, 3200, 768]
theorem n1956 : Done ms1956 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1956
def ms1957 : List Nat := [31, 480, 1537, 6145, 2592, 5184, 3200, 770]
theorem n1957 : Done ms1957 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1957
def ms1958 : List Nat := [31, 480, 1537, 6145, 2592, 5184, 3200, 4864]
theorem n1958 : Done ms1958 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1958
def ms1959 : List Nat := [31, 480, 1537, 6145, 2592, 5184, 3200]
theorem n1959 : Done ms1959 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1956
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1957
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1957
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1957
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1957
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1958
def ms1960 : List Nat := [31, 480, 1537, 6145, 2592, 5184]
theorem n1960 : Done ms1960 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1954
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1955
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1955
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1955
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1955
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1959
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1959
def ms1961 : List Nat := [31, 480, 1537, 6145, 2592]
theorem n1961 : Done ms1961 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543210 (by decide +kernel) n1316
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1946
  · exact Done.rename 0xbc9a876543120 (by decide +kernel) n1946
  · exact Done.rename 0xbc9a876541320 (by decide +kernel) n1946
  · exact Done.rename 0xbc9a876514320 (by decide +kernel) n1946
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1953
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1960
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1960
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1960
def ms1962 : List Nat := [31, 480, 1537, 6145]
theorem n1962 : Done ms1962 := by
  apply Done.branch 9 11 [2560, 2562, 2564, 2568, 2576, 2592, 2624, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1918
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1947
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1947
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1947
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1947
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1961
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1961
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1961
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1961
def ms1963 : List Nat := [31, 480, 1537, 6146, 2560]
theorem n1963 : Done ms1963 := by
  apply Done.branch 10 12 [5120, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1026
  · exact Done.rename 0xcab9876543021 (by decide +kernel) n1240
  · exact Done.rename 0xcab9876540321 (by decide +kernel) n1240
  · exact Done.rename 0xcab9876504321 (by decide +kernel) n1240
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1324
  · exact Done.rename 0xcab9875643210 (by decide +kernel) n1324
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n1324
  · exact Done.rename 0xcab9587643210 (by decide +kernel) n1324
def ms1964 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 48, 80, 144, 272]
theorem n1964 : Done ms1964 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1964
def ms1965 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 48, 80, 144, 784]
theorem n1965 : Done ms1965 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1965
def ms1966 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 48, 80, 144]
theorem n1966 : Done ms1966 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1964
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1965
  · exact Done.rename 0xbc9a876542310 (by decide +kernel) n1965
  · exact Done.rename 0xb9ca876541023 (by decide +kernel) n1965
  · exact Done.rename 0x9bac876540123 (by decide +kernel) n1965
def ms1967 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 48, 80, 656]
theorem n1967 : Done ms1967 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1967
def ms1968 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 48, 80]
theorem n1968 : Done ms1968 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1966
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1967
  · exact Done.rename 0xbc9a876542310 (by decide +kernel) n1967
  · exact Done.rename 0xb9ca876541023 (by decide +kernel) n1967
  · exact Done.rename 0x9bac876540123 (by decide +kernel) n1967
def ms1969 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 48, 592]
theorem n1969 : Done ms1969 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1969
def ms1970 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 48]
theorem n1970 : Done ms1970 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1968
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1969
  · exact Done.rename 0xbc9a876542310 (by decide +kernel) n1969
  · exact Done.rename 0xb9ca876541023 (by decide +kernel) n1969
  · exact Done.rename 0x9bac876540123 (by decide +kernel) n1969
def ms1971 : List Nat := [31, 480, 1537, 6146, 2564, 5128, 560]
theorem n1971 : Done ms1971 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1971
def ms1972 : List Nat := [31, 480, 1537, 6146, 2564, 5128]
theorem n1972 : Done ms1972 := by
  apply Done.branch 4 5 [48, 560, 1072, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1970
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1971
  · exact Done.rename 0xbc9a876542310 (by decide +kernel) n1971
  · exact Done.rename 0xb9ca876541023 (by decide +kernel) n1971
  · exact Done.rename 0x9bac876540123 (by decide +kernel) n1971
def ms1973 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3072]
theorem n1973 : Done ms1973 := by
  apply Done.branch 9 12 [4608, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1015
  · exact Done.rename 0xb9ac876540312 (by decide +kernel) n1234
  · exact Done.rename 0xb9ac876504312 (by decide +kernel) n1234
  · exact Done.rename 0xca9b875643210 (by decide +kernel) n1319
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1319
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1319
def ms1974 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3080, 4112]
theorem n1974 : Done ms1974 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1974
def ms1975 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3080, 4176]
theorem n1975 : Done ms1975 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1975
def ms1976 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3080, 4624]
theorem n1976 : Done ms1976 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1976
def ms1977 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3080]
theorem n1977 : Done ms1977 := by
  apply Done.branch 4 12 [4112, 4176, 4240, 4368, 4624] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1974
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1975
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1975
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1975
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1976
def ms1978 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3136, 4616]
theorem n1978 : Done ms1978 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1978
def ms1979 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3136, 4672]
theorem n1979 : Done ms1979 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1979
def ms1980 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3136, 4736]
theorem n1980 : Done ms1980 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1980
def ms1981 : List Nat := [31, 480, 1537, 6146, 2564, 5152, 3136]
theorem n1981 : Done ms1981 := by
  apply Done.branch 9 12 [4608, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9bca875643201 (by decide +kernel) n1319
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1978
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1978
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1979
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1980
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1980
def ms1982 : List Nat := [31, 480, 1537, 6146, 2564, 5152]
theorem n1982 : Done ms1982 := by
  apply Done.branch 10 11 [3072, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1973
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1977
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1977
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1981
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1981
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1981
def ms1983 : List Nat := [31, 480, 1537, 6146, 2564]
theorem n1983 : Done ms1983 := by
  apply Done.branch 10 12 [5120, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543021 (by decide +kernel) n1240
  · exact Done.rename 0xcab9876543021 (by decide +kernel) n1939
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1972
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1972
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1982
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1982
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1982
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1982
end EFLPairProofVijfVrij
