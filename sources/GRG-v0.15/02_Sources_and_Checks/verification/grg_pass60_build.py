from pathlib import Path
import numpy as np
p=Path('/mnt/data'); date='2026-11-29'; old='v0.12'; new='v0.13'
md=p/f'GRG_Condensed_Construction_{date}_{old}.md'; tex=p/f'GRG_Condensed_Construction_{old}.tex'
body=md.read_text().replace(old,new); latex=tex.read_text().replace(old,new)
obs=r'''**Relational visibility and signal geometry.** The earlier background-of-space constructions ask what the intervening relationship makes readable. A featureless view supplies no spatial landmarks; a calibrated signal supplies a relationship between bodies. In a stationary Euclidean setting, one-way travel delay $\Delta t_{ij}$ with synchronized clocks gives distance $d_{ij}=c\Delta t_{ij}$. If $D^2=(d_{ij}^2)$ and $H=I-\mathbf 1\mathbf 1^T/n$, the centered Gram matrix is $G=-HD^2H/2$. Its positive semidefinite factorization recovers the centered configuration up to orthogonal transformation. This is the original Simplics construction: geometric relations are read before coordinates are assigned. [Atlas BG1–BG2]

'''
obs_tex=r'''\paragraph{Relational visibility and signal geometry.} The earlier background-of-space constructions ask what the intervening relationship makes readable. A featureless view supplies no spatial landmarks; a calibrated signal supplies a relationship between bodies. In a stationary Euclidean setting, one-way travel delay $\Delta t_{ij}$ with synchronized clocks gives distance $d_{ij}=c\Delta t_{ij}$. If $D^2=(d_{ij}^2)$ and $H=I-\mathbf 1\mathbf 1^T/n$, the centered Gram matrix is $G=-HD^2H/2$. Its positive semidefinite factorization recovers the centered configuration up to orthogonal transformation. This is the original Simplics construction: geometric relations are read before coordinates are assigned. [Atlas BG1--BG2]

'''
geom=r'''**Causal shape and scale.** Light directions retain the null structure under $\widetilde g=e^{2\sigma}g$. Freely falling trajectories add connection information; independently calibrated scale-bearing measurements select a metric representative. If a positive reading $Q$ has known nonzero weight $w$ under this rescaling, then $Q_{\rm phys}=e^{-w\sigma}Q[g]$ gives $\sigma=w^{-1}\log(Q[g]/Q_{\rm phys})$. All readings of the same scale must recover the same value. In a surface with constant rescaling, area grows by $e^{2\sigma}$ and Gaussian curvature scales by $e^{-2\sigma}$, leaving the integrated turn unchanged. The same turn can therefore encode different scales. This is T2 expressed in areal holonomy. A common expansion and a local deviation can likewise be separated as $S=a e^b$, with $\dot S/S=\dot a/a+\dot b$ along the declared curve. The baseline supplies the reference for the local deviation. The earlier acoustic construction offers a physical example of propagation geometry, where a specified fluid flow changes signal travel and the recovered effective metric. [Atlas BG3–BG6]

'''
geom_tex=geom.replace('**Causal shape and scale.**',r'\paragraph{Causal shape and scale.}').replace('BG3–BG6','BG3--BG6')
assert body.count('## 3. Golden continuation')==1 and body.count('**Relative motion and transmission.**')==1
body=body.replace('## 3. Golden continuation',obs+'## 3. Golden continuation').replace('**Relative motion and transmission.**',geom+'**Relative motion and transmission.**')
assert latex.count(r'\section{Golden continuation}')==1 and latex.count(r'\paragraph{Relative motion and transmission.}')==1
latex=latex.replace(r'\section{Golden continuation}',obs_tex+r'\section{Golden continuation}').replace(r'\paragraph{Relative motion and transmission.}',geom_tex+r'\paragraph{Relative motion and transmission.}')
# Recheck all original numbered equations have remained intact.
import re
pat=r'\\tag\{[^}]+\}'
assert re.findall(pat,md.read_text())==re.findall(pat,body)
assert re.findall(pat,tex.read_text())==re.findall(pat,latex)
(p/f'GRG_Condensed_Construction_{date}_{new}.md').write_text(body)
(p/f'GRG_Condensed_Construction_{new}.tex').write_text(latex)
# New reproducible numerical controls: exact construction formula, simulated data only.
rng=np.random.default_rng(60); tests=0
for dim in range(1,5):
 for n in range(dim+1,dim+7):
  X=rng.normal(size=(n,dim)); Y=X-X.mean(axis=0); D=((X[:,None]-X[None,:])**2).sum(axis=-1); H=np.eye(n)-np.ones((n,n))/n; G=-H@D@H/2
  assert np.allclose(G,Y@Y.T); assert np.linalg.matrix_rank(G,tol=1e-8)==dim; tests+=1
for sigma in [-2,-1,-.25,0,.25,1,2]:
 for w in [-3,-2,-1,1,2,3]:
  Q=3.5; observed=np.exp(-w*sigma)*Q; assert np.isclose(np.log(Q/observed)/w,sigma); tests+=1
 for A,K in [(1,-2),(3,1),(2,0)]:
  assert np.isclose((A*np.exp(2*sigma))*(K*np.exp(-2*sigma)),A*K); tests+=1
 for a,b,f in [(2,.3,-.2),(1,0,1),(3,-.2,.5)]:
  assert np.isclose(a*np.exp(b),(a*np.exp(f))*np.exp(b-f)); tests+=1
print(f'{tests} synthetic controls passed (24 distance/Gram, 42 scale inverse, 21 areal holonomy, 21 baseline invariance).')
rec=p/f'GRG_Background_Structure_Recovery_{date}.md'
with rec.open('a') as f: f.write(f'\n## Verification\n\n`_grg_pass60.py` passed {tests} synthetic numerical controls: 24 distance/Gram and rank reconstructions, 42 weighted-scale inversions, 21 constant-scale curvature–area products, 21 common/local baseline invariances. These test the stated identities, not a physical measurement or a rerun of the archived Simplics test.\n')
oldatlas=p/f'GRG_Theorem_and_Source_Atlas_{date}_{old}.md'
newatlas=p/f'GRG_Theorem_and_Source_Atlas_{date}_{new}.md'
newatlas.write_bytes((f'# Theorem and Source Atlas — {new}\n\nPass 60: BG1–BG6 appended below the complete prior atlas. T1–T8 and original source records remain unchanged.\n\n---\n\n').encode()+oldatlas.read_bytes()+b'\n\n---\n\n'+rec.read_bytes())
old_audit=p/f'GRG_Foundational_Dependency_Audit_{date}_v0.37.md'
(p/f'GRG_Foundational_Dependency_Audit_{date}_v0.38.md').write_bytes(old_audit.read_bytes()+(f'\n\n## Pass 60 — Background structure recovery ({date})\n\nBG1–BG6 added to the study draft {new} and atlas. Sources: October black-space scale note, CCC v0.2 TeX, Ductus textbook, Universe in a Drop, mechanism-first reference excerpt. Separates visibility, signal-based distance recovery, conformal shape, scale calibration, local variation and propagation geometry from original physical medium interpretations. All original tagged equations retained. {tests} new synthetic controls passed. Complete previous atlas and audit retained. Outstanding original Simplics package and spectral-intimacy equations remain source-recovery tasks.\n').encode())
