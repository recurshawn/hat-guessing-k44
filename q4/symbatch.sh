cd ~/k44
for G in "xor1" "xor1,xor2" "rotA,rotB" "rotA+xor1,rotB+xor1" "rotA+trA" "rotB+trB" "tr" "rotAB+tr" "swapA,swapB" "rotA+neg,rotB+neg" "side" "side+tr" "rotAB" "trA" "xor1,side" "rotAB+xor1"; do
  echo "== 4 4 $G: $(timeout 2000 python3 symsearch.py 4 4 4 --gens "$G" --timeout 1500 | tr '\n' ' ')"
done
