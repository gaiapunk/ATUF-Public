"""Reproducible ATUF numerical/symbolic audit. Python 3; numpy, sympy, mpmath, matplotlib.
No numerical result here is a Lean kernel proof or a physical validation.
Run: python3 milestone_verify.py. Outputs figures/ and audit_results.json.
"""
import json
from pathlib import Path
import numpy as np
import sympy as sp
import mpmath as mp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'figures'
OUT.mkdir(exist_ok=True)
RNG = np.random.default_rng(6723)
results = {}

# Exact algebra: cyclic weighted permutation and Cartesian octupole.
d = sp.symbols('d0:7')
U = sp.zeros(7)
for k in range(7):
    U[(k+1)%7,k] = d[k]
assert U**7 == sp.prod(d)*sp.eye(7)
T = sp.Matrix([[1,0,0,1,0,1,0,0,0,0],
               [0,1,0,0,0,0,1,0,1,0],
               [0,0,1,0,0,0,0,1,0,1]])
R = sp.zeros(10,7)
for j,i in enumerate([0,1,2,3,4,6,7]): R[i,j]=1
R[5,0]=R[5,3]=R[8,1]=R[8,5]=R[9,2]=R[9,6]=-1
assert T.rank()==3 and R.rank()==7 and T*R==sp.zeros(3,7)
G = R.T*sp.diag(1,3,3,3,6,3,1,3,3,1)*R
assert G.is_positive_definite
p,u,A,f=sp.symbols('p u A f', real=True)
K=(p+u)**2+2*p**2-(3*p+u)**2/2
assert sp.expand(K-(u**2/2-p*u-3*p**2/2))==0
assert sp.expand(K.subs(u,p+sp.sqrt(4*p**2-2*f/A))+f/A)==0
results['exact_sympy']={'weighted_cycle':True,'trace_rank':3,
    'reconstruction_rank':7,'frobenius_gram':str(G.tolist()),'constraint_data_kinetic_identity':True}

# Independent finite-dimensional floating point verification.
m=np.arange(-3,4); k=np.arange(7); F=np.exp(-2j*np.pi*m[:,None]*k[None,:]/7)/np.sqrt(7)
S=np.roll(np.eye(7),1,axis=0)
Z=np.diag(np.exp(-2j*np.pi*m/7))
err=float(np.linalg.norm(F.conj().T@Z@F-S,2))
max_cycle=0.; max_transfer=0.; max_bell=0.; max_pt=0.
I7=np.eye(7); zero=np.zeros((7,7)); swap=np.block([[zero,I7],[I7,zero]])
X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z2=np.diag([1,-1])
for _ in range(1000):
    ds=np.exp(1j*RNG.uniform(-np.pi,np.pi,7)); V=S@np.diag(ds)
    max_cycle=max(max_cycle,float(np.linalg.norm(np.linalg.matrix_power(V,7)-np.prod(ds)*I7,2)))
    v=RNG.normal(size=7)+1j*RNG.normal(size=7); v/=np.linalg.norm(v)
    x=np.r_[v,np.zeros(7)]; max_transfer=max(max_transfer,float(np.linalg.norm((-1j*swap)@x-np.r_[np.zeros(7),-1j*v])))
    c=RNG.random()*np.exp(1j*RNG.uniform(-np.pi,np.pi)); rho=np.zeros((4,4),complex)
    rho[0,0]=rho[3,3]=.5;rho[0,3]=c/2;rho[3,0]=c.conjugate()/2
    pt=rho.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
    max_pt=max(max_pt,float(np.max(np.abs(np.linalg.eigvalsh(pt)-np.sort([.5,.5,-abs(c)/2,abs(c)/2])))))
    corr=np.array([[np.trace(rho@np.kron(a,b)).real for b in [X,Y,Z2]] for a in [X,Y,Z2]])
    ev=np.linalg.eigvalsh(corr.T@corr); B=2*np.sqrt(ev[-1]+ev[-2]);max_bell=max(max_bell,abs(B-2*np.sqrt(1+abs(c)**2)))
assert max(err,max_cycle,max_transfer,max_bell,max_pt)<1e-12
results['numerical_linear_algebra']={'trials':1000,'fourier_shift_error':err,
  'weighted_cycle_max_error':max_cycle,'state_transfer_max_error':max_transfer,
  'CHSH_max_error':max_bell,'partial_transpose_max_error':max_pt}

# Xi derivatives and unconditional convexity lower bound; no root list needed.
mp.mp.dps=45
xi=lambda s:s*(s-1)*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)/2
xi0=xi(mp.mpf('0.5'))
h=lambda u:mp.log(xi(mp.mpf('0.5')+u)/xi0)
# Avoid removable singularities s=0,1 in the x-grid.
w=lambda s:h(2*mp.sinh(s))
ps=[(-1)**(n+1)*n*mp.diff(h,0,2*n)/mp.factorial(2*n) for n in (1,2,3)]
p1,p2,p3=ps; variance=2*p1; M2=mp.exp(h(2)); lb=4*variance/M2**2
grid=np.linspace(-2.5,2.5,151)
curv=np.array([float(mp.diff(w,mp.mpf(float(x)),2)) for x in grid])
assert min(curv)>float(lb)
assert min(curv)>=float(4*variance)-1e-14
assert sp.Rational(3125,2052)<sp.Rational(25,16)
assert sp.Rational(25,16)**2<1+sp.Rational(5,2)**2/4
assert sp.Rational(5,2)**2/sp.Rational(25,16)==4
results['xi']={'dps':45,'p1':str(p1),'p2':str(p2),'p3':str(p3),'r2':str(p2/p1**2),'r3':str(p3/p1**3),
  'preliminary_lower_bound':str(lb),'sharp_minimum':str(4*variance),'w_second_zero':str(4*variance),'sample_min':float(min(curv)),
  'sample_points':len(grid),'interval_certified':False}

# Coherence as function of Riemann spectral scale, conditional on RH for xi identity.
ds=np.linspace(0,8,161)
cr=[];ci=[]
for t in ds:
    z=mp.mpc(0,mp.mpf(float(t))/p1)
    cr.append(float(abs(xi0/xi(mp.mpf('.5')+mp.sqrt(z)))))
    # matched mean p1 for an integer spectrum: z_int=i*t/zeta(2), P=π√z/sinh(π√z)
    zz=mp.mpc(0,mp.mpf(float(t))/mp.zeta(2))
    ci.append(1.0 if t==0 else float(abs(mp.pi*mp.sqrt(zz)/mp.sinh(mp.pi*mp.sqrt(zz)))))
cr=np.array(cr);ci=np.array(ci);bound=np.exp(-float(p2/p1**2)*ds**2/2)
assert np.all(cr>=bound-1e-12)
results['coherence_example']={'normalized_delta':4,'riemann':float(cr[80]),'integer':float(ci[80]),'lower_bound':float(bound[80]),'bell_riemann':float(2*np.sqrt(1+cr[80]**2))}

# Synchronized linear rates: constructive saturation of the improved bound.
# Each sector is visited once; shift d=3 causes 4 displacements of 3 and 3 of 4.
shift=3; a=np.arange(7); b=(a-shift)%7
slopes=np.sign(a-b); residual=float(np.sum(slopes*(a-b)))
assert residual==24
results['timing']={'L':1,'step_duration':1,'cycle_duration':7,'saturating_shift':3,'phase_difference':residual,'constant':24/49}

# Visuals: dark navy ink, arithmetic teal, gold for bounds; light paper.
plt.rcParams.update({'font.family':'DejaVu Sans','axes.spines.top':False,'axes.spines.right':False,
  'axes.labelcolor':'#233949','xtick.color':'#233949','ytick.color':'#233949','axes.titlesize':12,
  'figure.facecolor':'#f7fafc','axes.facecolor':'#f7fafc','font.size':10,'savefig.facecolor':'#f7fafc'})
navy='#17334a'; teal='#008d88'; gold='#bf781b'; blue='#5067ae'; gray='#526875'

fig,ax=plt.subplots(figsize=(8.5,4.5));ax.set_aspect('equal');ax.axis('off');ax.set_xlim(-1.45,3.25);ax.set_ylim(-1.3,1.38)
angle=np.pi/2-2*np.pi*np.arange(7)/7; pts=np.c_[np.cos(angle),np.sin(angle)]
for j,(x,y) in enumerate(pts):
    xx,yy=pts[(j+1)%7];ax.plot([0,x],[0,y],color='#c5d9e0',lw=1.3,zorder=1)
    ax.add_patch(FancyArrowPatch((x,y),(xx,yy),connectionstyle='arc3,rad=-.12',arrowstyle='-|>',mutation_scale=13,lw=1.8,color=teal,shrinkA=15,shrinkB=15))
    ax.scatter([x],[y],s=760,color=teal,zorder=3);ax.text(x,y,str(j),ha='center',va='center',color='white',fontweight='bold',fontsize=11,zorder=4)
ax.scatter([0],[0],s=1900,facecolors='#f7fafc',edgecolors=navy,lw=1.6,zorder=4);ax.text(0,.05,'Ω',ha='center',va='center',fontsize=22,color=navy,zorder=5);ax.text(0,-.18,'singlet',ha='center',fontsize=8,color=navy,zorder=5)
ax.text(1.35,.89,'THE ROTATING SEPTET',color=navy,fontweight='bold',fontsize=12)
ax.text(1.35,.62,'7 basis states  •  1 invariant label',color=gray,fontsize=10)
ax.text(1.35,.2,r'$U_7^7=I$'+'\n'+r'$(U_7D)^7=(\prod_k d_k)I$',fontsize=15,color=navy,linespacing=1.6)
ax.text(1.35,-.49,'The fixed vector space also includes\nthe uniform septet superposition.',color=gray,fontsize=9,linespacing=1.5)
fig.tight_layout();fig.savefig(OUT/'sevenfold.png',dpi=220,bbox_inches='tight');plt.close(fig)

fig,ax=plt.subplots(figsize=(8,4.1));ax.plot(grid,curv,color=teal,lw=2.5,label=r'$w_R^{\prime\prime}(s)$ (sampled)');ax.axhline(float(4*variance),color=gold,ls='--',lw=2,label='Sharp analytic minimum (numerical value)');ax.scatter([0],[float(4*variance)],color=navy,zorder=4);ax.set(yscale='log',xlabel='Strain s',ylabel='Potential curvature (log scale)',title='Arithmetic strong convexity');ax.grid(alpha=.17);ax.legend(loc='upper center',frameon=False,fontsize=9);fig.tight_layout();fig.savefig(OUT/'convexity.png',dpi=220);plt.close(fig)

fig,(ax,bx)=plt.subplots(1,2,figsize=(9,3.9));ax.plot(ds,cr,color=teal,lw=2.4,label='Riemann spectrum (RH)');ax.plot(ds,ci,color=blue,lw=2,label='Integer control');ax.plot(ds,bound,color=gold,lw=1.7,ls='--',label='Rigorous lower bound');ax.set(xlabel=r'Normalized phase $p_1\delta$',ylabel=r'$|C_R|$',title='Arithmetic coherence');ax.set_ylim(0,1.04);ax.legend(frameon=False,fontsize=8);ax.grid(alpha=.16)
bx.plot(ds,2*np.sqrt(1+cr**2),color=teal,lw=2.4);bx.plot(ds,2*np.sqrt(1+ci**2),color=blue,lw=2);bx.axhline(2,color=gold,ls='--',label='Classical limit');bx.set(xlabel=r'Normalized phase $p_1\delta$',ylabel='Optimized CHSH value',title='Two-mode Bell model');bx.set_ylim(1.98,2.87);bx.grid(alpha=.16);bx.legend(frameon=False,fontsize=8);fig.tight_layout();fig.savefig(OUT/'coherence.png',dpi=220);plt.close(fig)

fig,ax=plt.subplots(figsize=(9,3.7));ax.axis('off');ax.set_xlim(0,10);ax.set_ylim(0,4)
for x,title,sub,c in [(0.15,'PHOTON','radiation septet',teal),(3.85,'MEMORY','geometric octupole',navy),(7.55,'PHOTON','outgoing mode',teal)]:
    ax.add_patch(FancyBboxPatch((x,2.1),2.3,1.25,boxstyle='round,pad=.08,rounding_size=.14',facecolor=c,edgecolor='none'));ax.text(x+1.15,2.87,title,ha='center',color='white',fontweight='bold',fontsize=11);ax.text(x+1.15,2.47,sub,ha='center',color='white',fontsize=9)
for x,y in [(2.5,3.8),(6.2,7.5)]:ax.annotate('',xy=(y,2.73),xytext=(x,2.73),arrowprops=dict(arrowstyle='-|>',color=teal,lw=2))
ax.text(3.15,3.05,'swap',ha='center',color=gray,fontsize=9);ax.text(6.85,3.05,'swap',ha='center',color=gray,fontsize=9)
ax.add_patch(FancyBboxPatch((2.15,.25),5.7,1.05,boxstyle='round,pad=.06',facecolor='#fff1dc',edgecolor=gold));ax.text(5,.93,'OPEN PHYSICAL GATE',ha='center',color=gold,fontweight='bold',fontsize=10);ax.text(5,.53,'A causal, gapless gravitational memory is not derived.',ha='center',color=navy,fontsize=9);ax.plot([5,5],[1.35,2.05],color=gold,ls='--')
fig.tight_layout();fig.savefig(OUT/'memory.png',dpi=220);plt.close(fig)

(ROOT/'audit_results.json').write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps(results,indent=2))
