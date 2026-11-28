# Lean 4.33.1 checked the first 100 individual implications. First remaining goal:
# derive the final empty clause from h22Formula itself, discharging all hint premises.
from pathlib import Path
import sys
rows={i:[int(t) for t in line.split()[:-1]] for i,line in enumerate(open('green14/h22.cnf').read().splitlines()[1:],1)}
def typ(l): return f'c {abs(l)-1} = {str(l>0).lower()}'
def clause(row):return ' → '.join([typ(-l) for l in row]+['False'])
out=['namespace Green14Replay']
for line in open('green14/h22-sliced.lrat').read().splitlines()[:int(sys.argv[1])]:
 nums=list(map(int,line.split())); j=nums.index(0); idx=nums[0]; row=nums[1:j]; hints=nums[j+1:-1]
 out+=[f'theorem rup{idx} (c : Nat → Bool)']+[f'    (h{i} : {clause(rows[i])})' for i in hints]+[f'    : {clause(row)} := by']
 known={-l:f'a{k}' for k,l in enumerate(row)}
 if row:out+=['  intro '+' '.join(known.values())]
 for i in hints:
  r=rows[i]; todo=[l for l in r if -l not in known]; assert len(todo)<=1,(idx,i,todo)
  args=' '.join(known.get(-l,'opposite') for l in r)
  if not todo:out+=['  exact h'+str(i)+' '+args];break
  l=todo[0]; n=f'u{i}'; out += [f'  have {n} : {typ(l)} := by',f'    cases opposite : c {abs(l)-1} <;> first | rfl | exact False.elim (h{i} {args})'];known[l]=n
 rows[idx]=row
out+=['#print axioms rup'+str(idx),'end Green14Replay']
Path('green14/KernelRupPrefix.lean').write_text('\n'.join(out)+'\n')
