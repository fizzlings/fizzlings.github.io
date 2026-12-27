// Made by tools/site.mjs from site/ and web/. Change it there.
(()=>{
const PI=Math.PI,TAU=PI*2;let g=null,N=60;   // g: what is being drawn on. N: how many tiles the chain that is playing has, for its notes
// The rules of a chain. The game, the website, the level maker (tools/forge) and the checks all use this one file.
// Cells: 0 empty, 1-4 arrow up/right/down/left, 5 fires up+down, 6 fires left+right, 7 bomb, 8 fires all four ways, 9 storm,
// 10 rocket along its row, 11 rocket along its column, 12 magnet, 13 star (fires from its corners), 14 parrot.
// Ways to go: 0-3 up, right, down, left, then 4-7 up-right, down-right, down-left, up-left.
const DX=[0,1,0,-1,1,1,-1,-1],DY=[-1,0,1,0,-1,1,1,-1],FIRES=[[],[0],[1],[2],[3],[0,2],[1,3],[],[0,1,2,3],[],[1,3],[0,2],[0,1,2,3],[4,5,6,7],[]];
// What stands on a cell: 0 nothing, 1 a tile, 2 a tough tile with its shell on, 3 a locked tile, 10+n a frozen tile that needs n more pops.
// Tough tiles take two hits and fire both times. Frozen ones ignore every hit, then go off by themselves when the count runs out. Locked ones
// ignore every hit until their key has popped, and are ordinary tiles after that.
const SHELL=2,LOCK=3,ICE=10,FAR=60;                            // FAR: how many cells a shot can fly before it fizzles, so nothing can trap one for ever
const AGAIN=5,THROW=3,AIR=5;                                   // an echo's second shot comes that many ticks after the first. A catapult's bomb lands that many cells ahead, after that many ticks
const open=a=>a>0&&a!==LOCK&&a<=ICE;                           // it can be hit
// m, a level's extras. On tiles: tough [cell], ice [cell, pops], twin [cell, cell], ghost [cell], hop [cell] (frogs), shield [cell, sides: 1 top, 2 right, 4 bottom, 8 left],
// lock [key, cell, cell...], echo [cell], lob [cell] (catapults), dial [cell] (clockwork), paint [cell]. On gaps: gate [cell, cell] (portals), mirror [cell, 0 for / or 1 for \],
// fan [cell, way]. And wrap: shots that leave one side come back in on the other.
function stand(b,m){const a=new Uint8Array(b.length);for(let c=0;c<b.length;c++)a[c]=b[c]?1:0;if(m){for(const c of m.tough||[])a[c]=SHELL;for(const[c,n]of m.ice||[])a[c]=ICE+n;for(const l of m.lock||[])for(const c of l.slice(1))a[c]=LOCK}return a}
const LAID=new WeakMap(),BARE={gate:null,glass:null,twin:null,ghost:null,fan:null,hop:null,shield:null,key:null,echo:null,lob:null,paint:null,wrap:false};
function laid(m,n){
  if(!m||!(m.gate||m.mirror||m.twin||m.ghost||m.fan||m.hop||m.shield||m.lock||m.echo||m.lob||m.paint||m.wrap))return BARE;let p=LAID.get(m);if(p)return p;
  const pairs=l=>{if(!l||!l.length)return null;const a=new Int16Array(n).fill(-1);for(const[c,o]of l){a[c]=o;a[o]=c}return a},set=(l,v=1)=>{if(!l||!l.length)return null;const a=new Uint8Array(n);for(const q of l)if(Array.isArray(q))a[q[0]]=q[1]+(v-1);else a[q]=v;return a};
  p={...BARE,gate:pairs(m.gate),twin:pairs(m.twin),glass:set(m.mirror,2),ghost:set(m.ghost),fan:set(m.fan,2),hop:set(m.hop),shield:set(m.shield),echo:set(m.echo),lob:set(m.lob),paint:set(m.paint),wrap:!!m.wrap};
  if(m.lock&&m.lock.length){p.key=Array(n).fill(null);for(const[k,...l]of m.lock)p.key[k]=l}LAID.set(m,p);return p;
}
const BOUNCE=[null,[1,0,3,2,4,7,6,5],[3,2,1,0,6,5,4,7]];       // where a mirror sends a shot. One that flies along the glass goes straight on, one that hits it flat comes back
const sides=d=>d<4?1<<(d+2)%4:[4|8,1|8,1|2,4|2][d-4];          // the side of a tile that a shot flying that way hits. A corner has two
const hue=v=>v===6||v===8||v>9?5:v;                            // every white tile counts as one colour
// The tiles a lightning strike sets off, nearest first. With no such colour left, a storm takes the most common one.
function pack(W,b,alive,h,from,strict){
  const n={},q=[],x=from%W,y=from/W|0,far=c=>(c%W-x)**2+((c/W|0)-y)**2;
  for(let c=0;c<b.length;c++)if(open(alive[c])&&c!==from){const k=hue(b[c]);n[k]=(n[k]||0)+1}
  if(!n[h]&&!strict){h=0;for(const k of[1,2,3,4,5,7])if((n[k]||0)>(n[h]||0))h=k}
  for(let c=0;c<b.length;c++)if(open(alive[c])&&c!==from&&hue(b[c])===h)q.push(c);
  q.sort((p,r)=>far(p)-far(r)||p-r);q.from=from;return q;
}
// One tap (or a bomb or lightning powerup, by kind). Clears what pops out of `alive` and returns how many popped. Paint can change the arrows
// that are left: chain.board is the board as it is afterwards.
// Every shot moves one cell per tick. rec, if given, collects what the game needs to draw.
function chain(W,H,b,alive,start,kind,rec,m){
  const on=laid(m,b.length);let hits=[start],shots=[],segs=[],queues=[],cause={},said={},spoke={},later=[],pops=0,tick=0,cold=false,pull=false;if(on.paint)b=b.slice();if(rec){rec.end=rec.end||0;for(const k of['ev','segs','zaps','cracks','tinks','thaws','pairs','clangs','lobs','echoes','opens','paints'])rec[k]=rec[k]||[]}
  for(let c=0;c<alive.length;c++){if(alive[c]>ICE)cold=true;if(b[c]===12&&alive[c])pull=true}
  // A thrown bomb lands anywhere, even on an empty cell, and smashes ice, shells and locks around it.
  if(kind==='bomb')for(let j=-1;j<2;j++)for(let i=-1;i<2;i++){const x=start%W+i,y=(start/W|0)+j;if(x>=0&&y>=0&&x<W&&y<H&&alive[y*W+x])alive[y*W+x]=1}
  if(kind==='zap'){const q=pack(W,b,alive,hue(b[start]),start,true);if(q.length)queues.push(q)}
  // f: twice the cells flown, plus one for a rocket. mark: where a portal, mirror, fan or edge first turned it, and which way it left. k: 1 for a frog's shot that hasn't hopped yet
  const fire=(x,y,d,c,f,k)=>{shots.push(x,y,d,c,f,-1,k);if(rec){const s={x,y,d,c,t0:tick,t1:0,out:false};if(f)s.big=true;if(k)s.hop=[];rec.segs.push(s);segs.push(s)}};
  const go=(v,x,y,c)=>{for(const d of FIRES[v])fire(x,y,d,c,v===10||v===11?1:0,on.hop&&on.hop[c]?1:0)};
  // by: the tile that did it. A storm copies its colour, and a parrot what it does. v: what that was, if not the tile's own
  const hit=(c,by,v)=>{if(b[c]===9){const h=hue(b[by]);if(!(cause[c]<=h))cause[c]=h}if(b[c]===14&&said[c]===undefined)said[c]=v||(b[by]===14?spoke[by]||0:b[by]);hits.push(c)};
  while(hits.length||shots.length||queues.length||later.length){
    const blast=[],burst=[],opened=[],wet=[],before=pops;
    for(const q of later)if(q.t===tick&&!q.bomb)go(q.v,q.x,q.y,q.c);
    for(const c of hits){
      const a=alive[c],thrown=kind==='bomb'&&!tick;if(!a&&!thrown)continue;
      if(a>ICE||a===LOCK){if(rec)rec.tinks.push({t:tick,c});continue}
      if(a===SHELL){alive[c]=1;if(rec)rec.cracks.push({t:tick,c})}else if(a){alive[c]=0;pops++;if(rec)rec.ev.push({t:tick,c});if(on.twin&&on.twin[c]>=0&&alive[on.twin[c]]){burst.push(on.twin[c]);if(rec)rec.pairs.push({t:tick,a:c,b:on.twin[c]})}if(on.key&&on.key[c])opened.push(c);if(on.paint&&on.paint[c])wet.push(c)}
      let v=a?b[c]:0;const x=c%W,y=c/W|0;if(v===14)v=spoke[c]=said[c]||0;
      if(v===7||thrown)for(let j=-1;j<2;j++)for(let i=-1;i<2;i++){const nx=x+i,ny=y+j;if((i||j)&&nx>=0&&ny>=0&&nx<W&&ny<H)blast.push(ny*W+nx,c)}
      if(v===9){const q=pack(W,b,alive,cause[c],c);if(q.length)queues.push(q)}   // a storm copies the colour that hit it
      else if(on.lob&&on.lob[c]&&v&&v<5){let X=x+DX[v-1]*THROW,Y=y+DY[v-1]*THROW;if(on.wrap){X=(X+3*W)%W;Y=(Y+3*H)%H}const out=X<0||Y<0||X>=W||Y>=H;if(!out)later.push({t:tick+AIR,bomb:true,x:X,y:Y,c});if(rec){rec.lobs.push({t0:tick,t1:tick+AIR,c,d:v-1,x:X,y:Y,out});rec.end=Math.max(rec.end,tick+AIR)}}   // over everything in the way
      else if(v&&v!==7){go(v,x,y,c);if(on.echo&&on.echo[c]){later.push({t:tick+AGAIN,x,y,v,c});if(rec)rec.echoes.push({t:tick+AGAIN,c})}}   // a rocket goes both ways and through everything
    }
    if(cold&&pops>before)for(let c=0;c<alive.length;c++)if(alive[c]>ICE){alive[c]=Math.max(ICE,alive[c]-pops+before);if(alive[c]===ICE){alive[c]=1;burst.push(c);if(rec)rec.thaws.push({t:tick,c})}}
    for(const k of opened)for(const c of on.key[k])if(alive[c]===LOCK){alive[c]=1;if(rec)rec.opens.push({t:tick,c,k})}
    for(const c of wet){const to=[];for(let j=-1;j<2;j++)for(let i=-1;i<2;i++){const x=c%W+i,y=(c/W|0)+j,q=y*W+x;if((i||j)&&x>=0&&y>=0&&x<W&&y<H&&alive[q]&&b[q]&&b[q]<9&&b[q]!==7&&b[q]!==b[c]){b[q]=b[c];to.push(q)}}if(rec&&to.length)rec.paints.push({t:tick,c,to,v:b[c]})}
    cause={};said={};tick++;hits=burst;const next=[],keep=[];
    for(let i=0;i<shots.length;i+=7){
      let d=shots[i+2],x=shots[i]+DX[d],y=shots[i+1]+DY[d],turned=false,fixed=false,mark=shots[i+5],k=shots[i+6],s=rec&&segs[i/7];const by=shots[i+3],f=shots[i+4];
      if(x<0||y<0||x>=W||y>=H){if(!on.wrap){if(rec){s.t1=tick;s.out=true;rec.end=Math.max(rec.end,tick)}continue}x=(x+W)%W;y=(y+H)%H;fixed=true;if(rec){s.t1=tick;s.on=s.gone=true;s={x:x-DX[d],y:y-DY[d],d,c:by,t0:tick-1,t1:0,out:false,big:s.big};if(k)s.hop=[];rec.segs.push(s)}}   // it flies out on one side and in on the other
      const c=y*W+x;
      if(alive[c]){
        if(k){k=0;mark=-1;if(rec)s.hop.push(tick)}   // a frog's shot goes over the first tile, whatever it is
        else if(on.shield&&on.shield[c]&&!(f&1)&&(on.shield[c]&sides(d))===sides(d)){if(rec){s.t1=tick;rec.end=Math.max(rec.end,tick);rec.clangs.push({t:tick,c,d})}continue}
        else{const shut=!open(alive[c]);hit(c,by);if(shut||!(f&1||(on.ghost&&on.ghost[c]))){if(rec){s.t1=tick;rec.end=Math.max(rec.end,tick)}continue}mark=-1}}   // it stops here, unless it's a rocket or this is a ghost
      else if(on.gate&&on.gate[c]>=0){x=on.gate[c]%W;y=on.gate[c]/W|0;turned=fixed=true}
      else if(on.glass&&on.glass[c]){const e=BOUNCE[on.glass[c]][d];if(e!==d){d=e;turned=fixed=true}}
      else if(on.fan&&on.fan[c]){const e=on.fan[c]-1;if(e!==d){d=e;turned=fixed=true}}
      else if(pull&&!(f&1))for(let e=0;e<4;e++){const u=x+DX[e],v=y+DY[e];if(e!==d&&u>=0&&v>=0&&u<W&&v<H&&b[v*W+u]===12&&open(alive[v*W+u])){d=e;turned=true;mark=-1;break}}
      // Back where it was first turned, going the same way, with nothing hit since: it would circle for ever, so it ends here.
      const at=(y*W+x)*8+d;if(at===mark||f>2*FAR){if(rec){s.t1=tick;rec.end=Math.max(rec.end,tick)}continue}if(fixed&&mark<0)mark=at;
      next.push(x,y,d,by,f+2,mark,k);if(rec){if(turned){s.t1=tick;s.on=true;const q={x,y,d,c:by,t0:tick,t1:0,out:false,big:s.big};if(k)q.hop=[];rec.segs.push(q);keep.push(q)}else keep.push(s)}
    }
    for(let i=0;i<blast.length;i+=2)if(alive[blast[i]])hit(blast[i],blast[i+1],7);
    for(const q of later)if(q.t===tick&&q.bomb)for(let j=-1;j<2;j++)for(let i=-1;i<2;i++){const x=q.x+i,y=q.y+j;if(x>=0&&y>=0&&x<W&&y<H&&alive[y*W+x])hit(y*W+x,q.c,7)}
    later=later.filter(q=>q.bomb?q.t>tick:q.t>=tick);
    for(const q of queues)while(q.length){const c=q.shift();if(alive[c]&&!hits.includes(c)){if(rec)rec.zaps.push({t:tick,a:q.from,b:c});q.from=c;hits.push(c);break}}
    queues=queues.filter(q=>q.length);shots=next;segs=keep;
  }
  chain.board=b;return pops;
}
// After every tap, the clockwork arrows that are still standing turn a quarter. Gives back the board as it is then.
function wind(b,alive,m){if(!m||!m.dial||!m.dial.length)return b;const a=b.slice();for(const c of m.dial)if(alive[c]&&a[c]>0&&a[c]<5)a[c]=a[c]%4+1;return a}

// The home page scene: a town stacked out of your own tiles, and you on a firework, ready to go.
// There is a place for every world. The town is drawn once into a picture; only the rocket and its rider move.
const Town=(()=>{
const PI=Math.PI,TAU=PI*2,INK='#170b3b',PAPER='#fff9ee',SUN='#ffcf1f',ROPE='#e9b872';
const rgb=h=>[1,3,5].map(i=>parseInt(h.slice(i,i+2),16)),mix=(a,b,t)=>a.map((v,i)=>v+(b[i]-v)*t),css=(c,a=1)=>`rgba(${c.map(v=>v|0)},${a})`;
/* ---- the places ---- sky from top to horizon, two tones of ground, and landmarks as [where across, tile size, rows].
   r y g p w are the tile colours, k is coal, s is storm blue */
const CODE={r:1,y:2,g:3,p:4,w:5,k:7,s:9};
const PLACES=[
 {sky:'#2438d0 #58ccff',land:'#2bd990 #23c983',items:[[.5,1,'.r...........r.|.k.....r.....k.|.k.....k.....k.|ppp...ppp...ppp|www...www...www|wyw...wyw...wyw|www.w.www.w.www|wwwwwwwwwwwwwww|wywwywwwwwywwyw|wwwwwwwwwwwwwww|wwwwwwkkkwwwwww|wwwwwwkkkwwwwww']]},
 {sky:'#e8433a #ffc83d',land:'#f2a83c #e89a2c',items:[[.5,1,'.......y.......|......yyr......|......yyr......|.....yyyrr.....|....yyyyrrr....|....yyyyrrr....|...yyyyyrrrr...|..yyyyyyrrrrr..|..yyyyyyrrrrr..|.yyyyyyyrrrrrr.|yyyyyyyyrrrrrrr']]},
 {sky:'#0d86c4 #b4f0ff',land:'#ffdf9e #f8d189',items:[[.2,1.05,'...r...|..rrr..|..yyy..|..yyy..|.wwwww.|..rrr..|..rrr..|..www..|..www..|.rrrrr.|.rrrrr.|.wwkww.|.wwkww.'],[.83,.85,'...w...|...ww..|...www.|...wwww|...k...|rrrrrrr|.rrrrr.']]},
 {sky:'#4a21b8 #ff8ec4',land:'#3f52e8 #3546d6',items:[[.5,1.05,'bridge']]},
 {sky:'#1d1440 #6fc3a0',land:'#3b4a63 #35425a',night:true,items:[[.79,1.05,'w.......w|ww.....ww|.ww.r.ww.|..wwrww..|...wyw...|..wwrww..|.wwrrrww.|ww.rrr.ww|w.rrrrr.w|..rrkrr..|..rrkrr..'],[.17,.8,'..rrr..|.rrrrr.|rrrrrrr|.wwwww.|.wswkw.|.wwwkw.']]},
 {sky:'#150b5c #a3209c',land:'#5b27c4 #5122b2',night:true,items:[[.5,1.1,'wheel']]},
 {sky:'#2c0c45 #ff5a24',land:'#5a2a55 #4f244b',night:true,items:[[.5,1.1,'......ryr......|.....ryyyr.....|.....kryrk.....|....kkkrkkk....|....kkkrrkk....|...kkkkkrkkk...|..kkkkkkrrkkk..|..kkkkkkkrkkk..|.kkkkkkkkrrkkk.|kkkkkkkkkkrkkkk']]},
 {sky:'#c43a78 #ffd9e2',land:'#14a066 #11935d',items:[[.5,1,'.......y.......|......rrr......|....rrrrrrr....|......www......|.....wwkww.....|...rrrrrrrrr...|.....wwwww.....|....wwkwkww....|..rrrrrrrrrrr..|....wwwwwww....|...wwwkkkwww...|.rrrrrrrrrrrrr.|...wwwkkkwww...|...wwwkkkwww...']]},
 {sky:'#16246b #8fa6ff',land:'#dfe5ff #ced6fb',night:true,items:[[.22,1,'...y...|...g...|..ggg..|..ggg..|.yyyyy.|.ywwwy.|.ywkwy.|.ywwwy.|.yyyyy.|..yyy..|..yky..|..yyy..|..yky..|.yyyyy.'],[.8,.9,'.g.....g.|ggg...ggg|yyyyyyyyy|ykykykyky|yyyyyyyyy|ykykykyky|yyyyyyyyy']]},
 {sky:'#a01c40 #ffb52e',land:'#ff5330 #f4481f',items:[[.5,1.1,'..yyyyyyyyy..|yyyyyyyyyyyyy|y.yywyyyyyy.y|y.yywyyyyyy.y|yyyywyyyyyyyy|..yyyyyyyyy..|...yyyyyyy...|....yyyyy....|.....yyy.....|......y......|......y......|....kkkkk....|...kkkkkkk...']]},
 {sky:'#0b7f78 #d6f7a0',land:'#2f9fdc #2a94cf',items:[[.5,1.05,'..ggg.....ggg..|.gwwwg...gwwwg.|.gwkwg...gwkwg.|.gwwwgggggwwwg.|ggggggggggggggg|ggkgggggggggkgg|gggkkkkkkkkkggg|gggggrrrrrggggg|.ggggggggggggg.']]},
 {sky:'#4a3a9a #ffb38a',land:'#8d93b8 #828aae',items:[[.5,1,'w.w.w.......w.w.w|wwwww.......wwwww|wwkww.w.w.w.wwkww|wwkwwwwwwwwwwwkww|wwwwwwwwwwwwwwwww|wwrrrwwssswwyyyww|wwrrrwwssswwyyyww|wwwrwwwwswwwwywww|wwwwwwwwwwwwwwwww']]},
 {sky:'#2f8fe0 #e2f7ff',land:'#7ed957 #72cc4c',items:[[.3,1,'...rrrrr...|..rrywyrr..|.rrrywyrrr.|.rrrywyrrr.|.rrrywyrrr.|..rrywyrr..|...rywyr...|....rwr....|....k.k....|....kkk....|....kkk....|...........|...........'],[.83,.85,'..p..|.pyp.|ppypp|ppypp|.pyp.|..p..|...k.|..k..|...k.|..k..|.....|.....|.....|.....']]},
 {sky:'#0b1250 #5a66d9',land:'#183f99 #143789',night:true,items:[[.74,.62,'......y......|.....yyy.....|.....yyy.....|yyyyyyyyyyyyy|.yyyyyyyyyyy.|..yykyyykyy..|..yykyyykyy..|..yyyyyyyyy..|.yyyykkkyyyy.|.yyyyyyyyyyy.|yyyyy...yyyyy|yyy.......yyy|.............|.............|.............|.............|.............'],[.17,.85,'....w..|...ww..|..www..|.wwww..|wwwww..|....k..|rrrrrrr|.rrrrr.']]},
 {sky:'#1d1140 #d98032',land:'#8f5c2c #825326',items:[[.5,1.1,'...y.ysy.y...|.yyyyyryyyyy.|yysyyyyyyysyy|rrrrrrrrrrrrr|rkkkkkkkkkkkr|rrrrrryrrrrrr|rrrrryyyrrrrr|rrrrrykyrrrrr|rrrrryyyrrrrr|rrrrrrrrrrrrr']]},
 {sky:'#ff6f3d #ffe6b8',land:'#e9a05a #de944d',items:[[.5,1.05,'.rrrrr.....rrrrr.|.yyyyy.....yyyyy.|.rrrrr.....rrrrr.|.rrrrrrrrrrrrrrr.|.yyyyyyyyyyyyyyy.|.rrrrr.....rrrrr.|.rrrr.......rrrr.|rrrrr.......rrrrr|yyyyy.......yyyyy|rrrrrr.....rrrrrr|rrrrrr.....rrrrrr']]},
 {sky:'#069fbe #ccfff2',land:'#ffe08a #f5d376',items:[[.5,1.05,'..ggg...ggg..|.ggggg.ggggg.|gg..ggggg..gg|g..gggrggg..g|..gg.ryr.gg..|..g...y...g..|......y......|......y......|.....yy......|.....yy......|....yyy......']]},
 {sky:'#6a8f3c #fbf0b2',land:'#a3bf4f #98b446',items:[[.5,1.05,'.......krr.....|.......krrr....|.......w.......|......rwr......|.....rrwrr.....|....rrwwwrr....|...rrrwwwrrr...|..rrrrwkwrrrr..|.rrrrwwkwwrrrr.|rrrrrwkkkwrrrrr']]},
 {sky:'#2c4a80 #ffc3cf',land:'#c98f6a #bd845f',items:[[.5,.92,'........y........|.......rrr.......|......rrrrr......|.....rrrrrrr.....|.....wwwwwww.....|.....wwwkwww.....|.....wwwkwww.....|.....wwwkkww.....|.....wwwwwww.....|.....yyyyyyy.....|.rrr..yyyyy..rrr.|rrrrr.yykyy.rrrrr|pppppyyyyyyyppppp|pkpkpyyykyyypkpkp|pppppyyykyyyppppp']]},
 {sky:'#7a4be0 #ffd9f3',land:'#fff6e2 #f3e6cb',items:[[.5,1,'.....rrrrrrr.....|...rrrrrrrrrrr...|..rryyyyyyyyyrr..|.rryyyyyyyyyyyrr.|.ryyygggggggyyyr.|rryygggggggggyyrr|rryyggsssssggyyrr|ryyggsss.sssggyyr|ryyggss...ssggyyr|ryyggss...ssggyyr']]},
 {sky:'#141d66 #ff9ad1',land:'#ffb62e #f7ab1f',night:true,items:[[.5,.95,'....sssss....|..ssggssggs..|.sggggsgggss.|.sggggssggss.|ssggggssssgss|sssggsssssggs|sssggsssssggs|.ssgsssssggs.|.ssssgggssss.|..sssgggsss..|y...sssss...y|.yy...y...yy.|...yyyyyyy...']]}
].map(p=>({...p,top:rgb(p.sky.slice(0,7)),low:rgb(p.sky.slice(8)),near:p.land.slice(0,7),far:p.land.slice(8)}));
const ORDER=[0,2,1,8,5,7,3,9,4,6,10,11,12,13,14,15,16,17,18,19,20],place=world=>PLACES[ORDER[Math.min(20,world)]];   // castle, lighthouse, pyramid, snow, fairground, pagoda, twin towers, trophy, old windmill, volcano, then the ten new tiles' own: frog, shields, kites, star, treasure, canyon, palm, camp, clock, rainbow. And a globe
const sheet=(w,h,dpr)=>{const c=document.createElement('canvas');c.width=Math.ceil(w*dpr);c.height=Math.ceil(h*dpr);const k=c.getContext('2d');k.scale(dpr,dpr);return[c,k]};
// o: w h dpr, line (the horizon), floor (where the rocket stands), s (its scale), stack (whether the loose tiles are piled up), P (the place), block(k,size,colour) and tile(k,size,kind)
function build(o){
  const{w,h,dpr,line,floor,P,block,tile}=o,[c,k]=sheet(w,h,dpr),cx=w/2,wide=Math.min(w,560,o.s*375);let seed=7;const r=()=>(seed=seed*16807%2147483647)/2147483647;
  // sky: clouds by day, stars by night
  if(P.night){k.fillStyle='#fff';for(let i=0;i<34;i++){const x=r()*w,y=r()*line*.86,z=1+r()*2.2;k.globalAlpha=.35+.5*r();k.fillRect(x-z,y-z/3,z*2,z*.67);k.fillRect(x-z/3,y-z,z*.67,z*2)}k.globalAlpha=1}
  else{k.fillStyle='rgba(255,255,255,.34)';for(const[x,y,z]of[[-.42,.3,1],[.4,.22,1.15],[-.2,.5,.7],[.3,.56,.8],[-.47,.68,.9]]){const u=wide*.052*z,X=cx+x*wide,Y=line*y;k.beginPath();k.arc(X-u*1.5,Y,u,0,TAU);k.arc(X,Y-u*.6,u*1.4,0,TAU);k.arc(X+u*1.7,Y,u*1.05,0,TAU);k.rect(X-u*1.5,Y,u*3.2,u);k.fill()}}
  // far hills
  const haze=mix(P.low,P.top,.2);k.fillStyle=css(mix(haze,rgb(P.far),.35));k.beginPath();for(const[x,a,b]of[[-.46,.3,.085],[-.1,.26,.05],[.24,.3,.07],[.52,.26,.1]])k.ellipse(cx+x*w,line+2,a*w,b*h,0,0,TAU);k.fill();
  // the landmark, softened by the air in front of it so you stand out
  const[lc,lk]=sheet(w,h,dpr),unit=wide/19;
  for(const[x,z,art]of P.items){const s=unit*z,X=cx+(x-.5)*wide;
    if(art==='wheel'){wheel(lk,X,line-s*7.6,s,block);continue}if(art==='bridge'){bridge(lk,X,line,s,block);continue}
    const rows=art.split('|'),x0=X-rows[0].length*s/2,y0=line+s*.3-rows.length*s;
    rows.forEach((q,y)=>[...q].forEach((ch,i)=>{if(ch==='.')return;lk.save();lk.translate(x0+(i+.5)*s,y0+(y+.5)*s);block(lk,s*1.13,CODE[ch]);lk.restore()}))}
  lk.globalCompositeOperation='source-atop';lk.setTransform(1,0,0,1,0,0);lk.fillStyle=css(mix(P.low,P.top,.25),.3);lk.fillRect(0,0,lc.width,lc.height);k.drawImage(lc,0,0,w,h);
  // the ground: a checked play mat running away to the horizon
  k.fillStyle=P.near;k.fillRect(0,line,w,h-line);k.fillStyle=P.far;const d=h-line,rows=9,Y=j=>line+d*(j/rows)**2.1,near=wide*.3,thin=near*.11,n=Math.ceil(w/2/thin)+1;
  for(let j=0;j<rows;j++){const a=Y(j),b=Y(j+1),wa=thin+(near-thin)*(a-line)/d,wb=thin+(near-thin)*(b-line)/d,m=Math.min(n,Math.ceil(w/2/wa)+1);for(let i=-m;i<m;i++)if((i+j)&1){k.beginPath();k.moveTo(cx+i*wa,a);k.lineTo(cx+(i+1)*wa,a);k.lineTo(cx+(i+1)*wb,b);k.lineTo(cx+i*wb,b);k.fill()}}
  const g=k.createLinearGradient(0,line,0,line+d*.4);g.addColorStop(0,css(mix(P.low,P.top,.25),.5));g.addColorStop(1,css(P.low,0));k.fillStyle=g;k.fillRect(0,line,w,d*.4);
  k.fillStyle=css(rgb(INK),.18);k.fillRect(0,line-1,w,2.500);
  // loose tiles either side of the launch pad
  const pile=(x,s,cols)=>cols.forEach(([dx,dy,v,a=0])=>{if(dy&&!o.stack)return;if(!dy){k.fillStyle=css(rgb(INK),.22);k.beginPath();k.ellipse(x+dx*s,floor+s*.05,s*.56,s*.13,0,0,TAU);k.fill()}k.save();k.translate(x+dx*s,floor-s*(.42+dy*.92));k.rotate(a);tile(k,s,v);k.restore()});
  const s=wide*.128;pile(cx-wide*.405,s,[[-.52,0,3],[.5,0,2,.05],[-.05,1,1,-.09]]);pile(cx+wide*.41,s,[[-.42,0,4,-.04],[.6,0,1],[.12,1,7,.12]]);
  return c;
}
function wheel(k,x,y,s,block){   // a Ferris wheel, for the fairground
  const R=s*6.200,line=(a,b,c,d,w,col)=>{k.lineCap='round';k.strokeStyle=INK;k.lineWidth=w+s*.18;k.beginPath();k.moveTo(a,b);k.lineTo(c,d);k.stroke();k.strokeStyle=col;k.lineWidth=w;k.stroke()};
  line(x,y,x-s*3.4,y+s*7.7,s*.5,SUN);line(x,y,x+s*3.4,y+s*7.7,s*.5,SUN);for(let i=0;i<6;i++){const a=i*PI/6+.13;line(x-Math.cos(a)*R,y-Math.sin(a)*R,x+Math.cos(a)*R,y+Math.sin(a)*R,s*.16,PAPER)}
  for(const[w,c]of[[s*.62,INK],[s*.34,PAPER]]){k.strokeStyle=c;k.lineWidth=w;k.beginPath();k.arc(x,y,R,0,TAU);k.stroke()}
  for(let i=0;i<12;i++){const a=i*PI/6+.13;k.save();k.translate(x+Math.cos(a)*R,y+Math.sin(a)*R+s*.2);block(k,s*1.7,1+i%4);k.restore()}k.save();k.translate(x,y);block(k,s*1.9,5);k.restore();
}

function bridge(k,x,y,s,block){   // a suspension bridge, for the harbour
  const T=s*5.2,top=y-s*11.4,deck=y-s*3.4,cable=(w,path)=>{k.lineCap='round';for(const[c,q]of[[INK,w+s*.2],[PAPER,w]]){k.strokeStyle=c;k.lineWidth=q;k.beginPath();path();k.stroke()}};
  const sag=u=>top+s*.6+(deck-top-s*1.5)*(1-u*u);
  for(let i=-4;i<=4;i++){const X=x+i*T/5;cable(s*.09,()=>{k.moveTo(X,sag(i/5));k.lineTo(X,deck)})}
  for(const q of[-1,1])for(let i=1;i<5;i++){const u=i/5,X=x+q*(T+u*s*4.6);cable(s*.09,()=>{k.moveTo(X,top+s*.6+(deck-top-s)*u);k.lineTo(X,deck)})}
  cable(s*.26,()=>{for(let i=-20;i<=20;i++)k.lineTo(x+i*T/20,sag(i/20))});for(const q of[-1,1])cable(s*.26,()=>{k.moveTo(x+q*T,top+s*.6);k.lineTo(x+q*(T+s*4.8),deck)});
  const put=(X,Y,v)=>{k.save();k.translate(X,Y);block(k,s*1.13,v);k.restore()};for(let i=-10;i<=10;i++)put(x+i*s,deck+s*.5,i&1?4:5);
  for(const q of[-1,1])for(let j=0;j<12;j++)for(const d of j===3||j===7?[-1,0,1]:[-.5,.5])put(x+q*T+d*s,top+s*.5+j*s,1);
}

/* ---- you, on a firework ---- drawn on a pad 260 wide with its feet at 0,0 */
const part=(k,fill,w,path)=>{k.beginPath();path();k.lineJoin='round';k.strokeStyle=INK;k.lineWidth=w;k.stroke();k.fillStyle=fill;k.fill()};
const rope=(k,w,path)=>{k.lineCap=k.lineJoin='round';k.beginPath();path();k.strokeStyle=INK;k.lineWidth=w+7;k.stroke();k.strokeStyle=ROPE;k.lineWidth=w;k.stroke()};
const spark=(k,x,y,r,t)=>{for(const[q,c]of[[1.35,INK],[1,SUN],[.55,'#fff']]){k.fillStyle=c;k.beginPath();for(let i=0;i<14;i++){const a=t*3+i*PI/7,m=r*q*(i%2?.52:1+.22*Math.sin(t*31+i*2));k.lineTo(x+Math.cos(a)*m,y+Math.sin(a)*m)}k.closePath();k.fill()}};
// o: x y s, t (seconds), v (colour of your block), fly (0 on the pad, 1 gone), hop, beat, wave, look [x,y], blink 0-1, block()
function hero(k,o){
  const{t,v,fly,hop,beat,blink,look,block,rr}=o,nod=Math.sin(beat*PI)**2,T=106;
  k.save();k.translate(o.x,o.y);k.scale(o.s,o.s);
  // pad
  if(o.pad>0){k.globalAlpha=o.pad;k.fillStyle=css(rgb(INK),.26);k.beginPath();k.ellipse(0,1,112,13,0,0,TAU);k.fill();for(const[a,b]of[[[-58,-2],[-14,-66]],[[34,-2],[-6,-70]],[[-6,-2],[-52,-54]],[[74,-2],[26,-74]]])rope(k,9,()=>{k.moveTo(...a);k.lineTo(...b)});k.globalAlpha=1}
  // up and away: it noses up as it goes
  const e=fly*fly,sway=fly?0:Math.sin(beat*PI/2)*.012;k.translate(e*150+(fly?Math.sin(t*70)*2:0),-94-e*1250-hop*46);k.rotate(-.4-fly*.85+sway);
  // stick, flame, fins
  rope(k,8,()=>{k.moveTo(-70,10);k.lineTo(-172,10)});
  if(fly){const f=1+.25*Math.sin(t*90);for(const[l,w,c]of[[150,38,INK],[138,31,'#ff5330'],[100,22,SUN],[58,12,'#fff']]){k.fillStyle=c;k.beginPath();k.moveTo(-84,-w*.7);k.quadraticCurveTo(-84-l*.5*f,-w,-84-l*f,0);k.quadraticCurveTo(-84-l*.5*f,w,-84,w*.7);k.fill()}}
  const fin=q=>part(k,SUN,9,()=>{k.moveTo(-34,30*q);k.quadraticCurveTo(-60,42*q,-70,68*q);k.lineTo(-108,68*q);k.quadraticCurveTo(-102,40*q,-84,24*q);k.closePath()});fin(-1);fin(1);
  part(k,'#4a3a86',9,()=>rr(k,-94,-24,22,48,6));
  // your far arm, waving
  const w=Math.sin(t*7)*.16*o.wave-nod*.1;limb(k,-52,-96,-88,-104,-84+w*52,-150+Math.abs(w)*12);glove(k,-85+w*58,-162+Math.abs(w)*12,-.2+w*1.6);
  // body: striped card, pointed cap
  part(k,'#39c8ff',9,()=>rr(k,-82,-34,136,68,13));k.save();rr(k,-82,-34,136,68,13);k.clip();k.fillStyle=PAPER;for(let x=-104;x<70;x+=46){k.beginPath();k.moveTo(x,34);k.lineTo(x+20,-34);k.lineTo(x+42,-34);k.lineTo(x+22,34);k.fill()}k.fillStyle=css(rgb(INK),.17);k.fillRect(-90,14,160,30);k.fillStyle='rgba(255,255,255,.6)';rr(k,-74,-27,122,7,3.500);k.fill();k.restore();
  part(k,'#ff5330',9,()=>{k.moveTo(58,-38);k.quadraticCurveTo(98,-31,120,0);k.quadraticCurveTo(98,31,58,38);k.closePath()});k.save();k.clip();k.fillStyle=css(rgb(INK),.17);k.fillRect(50,14,90,40);k.fillStyle='rgba(255,255,255,.5)';k.beginPath();k.ellipse(80,-19,17,5,.38,0,TAU);k.fill();k.restore();
  part(k,PAPER,9,()=>rr(k,48,-38,13,76,5));
  // you: your block, in whatever look you're wearing, with a lit fuse for a cowlick
  k.save();k.translate(-14,-82+nod*3.500);k.rotate(.16+(nod-.5)*.035);
  const top=-T*.44;rope(k,6,()=>{k.moveTo(3,top+4);k.bezierCurveTo(0,top-18,24,top-14,21,top-30)});spark(k,21,top-35,10,t);
  k.save();k.scale(1+nod*.022,1-nod*.022);block(k,T,v);k.restore();
  const wide=fly>0,R=T*(wide?.185:.165),ey=-T*.13;
  for(const q of[-1,1]){const x=q*T*.19;k.fillStyle=INK;k.beginPath();k.arc(x,ey,R+5,0,TAU);k.fill();k.fillStyle='#fff';k.beginPath();k.arc(x,ey,R,0,TAU);k.fill();
    if(blink>.02&&!wide){k.save();k.beginPath();k.arc(x,ey,R+.5,0,TAU);k.clip();k.fillStyle=INK;k.fillRect(x-R-1,ey-R-1,2*R+2,(2*R+2)*blink);k.restore()}
    if(blink<.6||wide){k.fillStyle=INK;k.beginPath();k.arc(x+look[0]*R*.38,ey+look[1]*R*.38,R*(wide?.4:.56),0,TAU);k.fill();k.fillStyle='#fff';k.beginPath();k.arc(x+look[0]*R*.38-R*.18,ey+look[1]*R*.38-R*.2,R*.17,0,TAU);k.fill()}}
  k.save();k.beginPath();if(wide)k.ellipse(0,T*.19,T*.1,T*.12,0,0,TAU);else{k.moveTo(-T*.2,T*.105);k.quadraticCurveTo(0,T*.16,T*.2,T*.105);k.quadraticCurveTo(T*.15,T*.31,0,T*.31);k.quadraticCurveTo(-T*.15,T*.31,-T*.2,T*.105)}k.closePath();k.lineJoin='round';k.strokeStyle=INK;k.lineWidth=5;k.stroke();k.fillStyle='#5a1038';k.fill();k.clip();k.fillStyle='#ff6f91';k.beginPath();k.ellipse(0,T*.33,T*.13,T*.09,0,0,TAU);k.fill();k.restore();
  k.restore();
  // near side: legs that keep time, and a hand on the cap
  const kick=q=>Math.sin(beat*PI+q)*3;for(const[x,q]of[[-40,0],[4,PI]]){const f=kick(q);limb(k,x,-36,x-3,-14,x+2+f,4);k.save();k.translate(x+8+f,14);k.rotate(.16+f*.03);part(k,'#ff8ad6',9,()=>rr(k,-15,-11,33,20,9));k.fillStyle='rgba(255,255,255,.45)';rr(k,-8,-7,16,4,2);k.fill();k.restore()}
  limb(k,34,-84,64,-84,68,-54);glove(k,70,-46,1.2);
  k.restore();
}
function limb(k,x,y,a,b,c,d){k.lineCap='round';k.strokeStyle=INK;k.lineWidth=11;k.beginPath();k.moveTo(x,y);k.quadraticCurveTo(a,b,c,d);k.stroke()}
function glove(k,x,y,a){k.save();k.translate(x,y);k.rotate(a);k.fillStyle=INK;const blob=(g)=>{k.beginPath();k.arc(0,0,12+g,0,TAU);k.fill();for(const[q,z]of[[-.66,15],[0,18],[.66,15]]){k.beginPath();k.arc(Math.sin(q)*z,-Math.cos(q)*z,5.200+g,0,TAU);k.fill()}k.beginPath();k.arc(14.500,3,5+g,0,TAU);k.fill()};blob(4.500);k.fillStyle=PAPER;blob(0);k.restore()}
return{place,PLACES,build,hero,spark};
})();

// The home page: you and two friends on a stage, in front of a landmark of toy blocks. They are the characters of the launch video, rendered in 3D (art/home),
// and put together here piece by piece, so that everybody moves by themselves. Until the pictures are there, or if one is missing, the drawn town (town.js) stands in.
const Stage=(()=>{
const PI=Math.PI,TAU=PI*2,INK='#170b3b',clamp=(v,a,b)=>Math.max(a,Math.min(b,v)),lerp=(a,b,t)=>a+(b-a)*t,ease=u=>{u=clamp(u,0,1);return u*u*(3-2*u)},hump=u=>u>0&&u<1?Math.sin(u*PI):0,mix=(a,b,t)=>a.map((v,i)=>lerp(v,b[i],t));
/* ---- the pictures ---- all measured in the pixels they were rendered in: a character is U wide and stands on FOOT in its picture. Your feet are at MID, FLOOR in a backdrop.
   There are two of those for every place: back, for phones, and wide, W2 across, for windows that back is too narrow for */
const U=436,SIZE=[512,760],FOOT=[256,752],EYES=[-107,107],EYE=-336.6,PUPIL=66,TIP=[206.300,-698.900],MID=540,FLOOR=1792,LINE=1052,W=1080,W2=2560,H=2340,MARKS=[[190,732,707,584],[182,772,724,544],[173,739,791,572],[56,798,986,583],[125,742,890,570],[287,751,514,562],[146,770,796,548],[276,740,531,572],[198,740,793,572],[256,735,572,577],[164,842,760,474],[138,862,815,455],[172,824,751,486],[321,741,440,404],[194,768,697,548],[119,738,855,580],[209,741,666,569],[164,794,760,523],[224,740,638,574],[138,818,815,499],[256,737,572,575]];   // MARKS: where each landmark lies in its backdrop, as [left, top, width, height]
const COLOURS=['red','yellow','green','pink'],FACES=['smile','half','shut','laugh','wow'],pics=new Map();
// A picture counts as here once it is unpacked, not when it has arrived: Safari draws nothing while it is still at it, and every copy below is made only once.
const pic=n=>{let p=pics.get(n);if(!p){p={ok:false,bad:false,el:new Image()};pics.set(n,p);const e=p.el,yes=()=>{p.ok=true};e.onload=()=>{e.decode?e.decode().then(yes,yes):yes()};e.onerror=()=>{p.bad=true};e.src='art/home/'+n+'.webp'}return p};
const crew=v=>[v,v%4+1,(v+1)%4+1].map(c=>COLOURS[c-1]);   // you, and the friend on either side
// Which backdrop for this window: the wide one where the other is too narrow. If only the other one is here so far, that one will do, so that nothing
// goes away when a phone is folded or unfolded, or turned. And for a wide one that never comes, too.
const sky=(n,o)=>{const[a,b]=wide(o)?['wide-','back-']:['back-','wide-'],p=pic(a+n),q=pics.get(b+n);return((q&&q.ok&&!p.ok)||(p.bad&&a==='wide-')?b:a)+n};
const needs=(n,o)=>[...(o.set||[sky(n,o),'mark-'+n]),'glove-open','glove-paw','pupil',...COLOURS.slice(0,3).flatMap(c=>FACES.map(f=>c+'-'+f))].map(pic);
// Is everything here for this place, in this window? (o.set: other pictures for the place itself. The website has some.) The first time anybody asks, the pictures are sent for. missing: one of them didn't come. again: next time, ask for those once more.
const ready=(n,o)=>needs(n,o).every(p=>p.ok),missing=(n,o)=>needs(n,o).some(p=>p.bad),again=()=>{for(const[k,p]of pics)if(p.bad)pics.delete(k)};

/* ---- at the size they are shown in ---- quicker to draw than a big picture that has to be made smaller again for every frame. They are made one by one, a frame each */
let fine=1,size='',jobs=[];const small=new Map();
function sprite(n,z){const key=n+'|'+z;let c=small.get(key);if(!c){const e=pic(n).el;c=document.createElement('canvas');c.width=Math.ceil(e.naturalWidth*z*fine);c.height=Math.ceil(e.naturalHeight*z*fine);const k=c.getContext('2d');k.imageSmoothingQuality='high';k.drawImage(e,0,0,c.width,c.height);small.set(key,c)}return c}
const spots={};function spot(rgb,mid){const key=rgb+mid;let c=spots[key];if(!c){c=spots[key]=document.createElement('canvas');c.width=c.height=128;const k=c.getContext('2d'),g=k.createRadialGradient(64,64,0,64,64,64);g.addColorStop(0,`rgba(${rgb},1)`);g.addColorStop(mid,`rgba(${rgb},${1-mid*.82})`);g.addColorStop(1,`rgba(${rgb},0)`);k.fillStyle=g;k.fillRect(0,0,128,128)}return c}

/* ---- who stands where ---- o: floor (the ground line) and s (the size) as game.js works them out for every window, u (how wide you are), w h (the window) */
const stand=o=>o.floor-3*o.s,F=.72,BACK=.30;   // your feet. The friends are F of your size, and stand BACK of your width behind you
// How wide you are, and how far out the friends stand on either side: as far as the window and the round buttons on that side let them, and 0 where there is no
// room for one at all. If it helps, everybody is a little smaller. buttons: on the left and on the right, for each how far from the middle it begins, and where it ends
function plan(o,w,buttons){
  const y0=stand(o),at=k=>{const u=o.s*136*k;return{u,sides:buttons.map(l=>l.reduce((d,[x,low])=>low>y0-u*(BACK+F*1.24)?Math.min(d,x-u*F*.55):d,clamp(w/2-u*F*.57-3,u*.7,u*1.08)))}},all=[1,.95,.9,.86].map(at),{u,sides}=all.find(p=>p.sides.every(d=>d>=p.u*.84))||all[0];
  return{u,sides:sides.map(d=>d<u*.8?0:d),high:sides.map((d,i)=>buttons[i].reduce((h,[x,low])=>x<d+u*F*.5?Math.min(h,Math.max(.04,(y0-low)/u-BACK-F*1.03)):h,.21))};   // high: how far each friend can hop, in your widths, before the button above covers the eyes
}
const scale=o=>Math.max(o.s*136/U,stand(o)/FLOOR,Math.min(o.w/W,(stand(o)-o.h*.26)/(FLOOR-LINE))),wide=o=>W*scale(o)<o.w-1;   // how big the backdrop is: as you are, up to the top of the window, and across it
// Who is under a finger? 0: you, 1 and 2: the friend on the left and on the right, -1: nobody.
function hit(o,x,y){const u=o.u,y0=stand(o),[l,r]=o.sides,at=(a,b,z)=>Math.abs(x-a)<u*.56*z&&y<b+u*.06&&y>b-u*1.55*z;return at(o.x,y0,1)?0:l&&at(o.x-l,y0-BACK*u,F)?1:r&&at(o.x+r,y0-BACK*u,F)?2:-1}

/* ---- the backdrop ---- put together once for a window, in two layers, so that fireworks go off behind the landmark. o: as above, and dpr, n (which place), P (its
   colours), top (where the name of the game ends: a landmark that would reach up behind it is drawn smaller, though not below .62, and none is wider than the window). If a window is wider still, the sides are filled with its reflection */
function build(o){
  const{w,h,dpr,u,n,P,top}=o,floor=stand(o),c=document.createElement('canvas'),k=c.getContext('2d');c.width=Math.ceil(w*dpr);c.height=Math.ceil(h*dpr);k.scale(dpr,dpr);k.imageSmoothingQuality='high';if(size!==u+'|'+dpr){size=u+'|'+dpr;fine=dpr;small.clear()}
  const q=scale(o),name=sky(n,o),W0=name[0]==='w'?W2:W,back=pic(name).el,mark=pic('mark-'+n).el,x=w/2-(MID+(W0-W)/2)*q,y=floor-FLOOR*q,bw=W0*q,bh=H*q;
  k.fillStyle=P.near;k.fillRect(0,0,w,h);const g=k.createLinearGradient(0,y,0,y+LINE*q);g.addColorStop(0,`rgb(${P.top})`);g.addColorStop(1,`rgb(${P.low})`);k.fillStyle=g;k.fillRect(0,0,w,Math.max(0,floor));
  const many=Math.ceil(Math.max(0,x)/bw);for(let i=-many;i<=many;i++){k.save();k.translate(x+i*bw+(i&1?bw:0),y);k.scale(i&1?-1:1,1);k.drawImage(back,-.5,0,bw+1,bh);k.restore()}
  if(y+bh<h)k.drawImage(c,0,Math.floor((y+bh-2)*dpr),c.width,1,0,y+bh-1,w,h-y-bh+1);   // a window that is taller than the picture: the floor goes on
  const[mx,my,mw,mh]=MARKS[n],foot=y+(my+mh)*q,f=Math.min(q*clamp((foot-top)/(mh*q),.62,1),w*.94/mw),m=document.createElement('canvas'),z=m.getContext('2d');m.width=Math.ceil(mw*f*dpr);m.height=Math.ceil(mh*f*dpr);z.imageSmoothingQuality='high';z.drawImage(mark,0,0,m.width,m.height);
  // The top of the sky fades out, so that it has no edge when the scene drops away. What is missing there is a picture of its own, for as long as it stands still.
  const lid=document.createElement('canvas'),t=lid.getContext('2d'),e=k.createLinearGradient(0,0,0,h*.2);lid.width=c.width;lid.height=Math.ceil(c.height*.2);t.drawImage(c,0,0);e.addColorStop(0,'#000');e.addColorStop(1,'rgba(0,0,0,0)');k.globalCompositeOperation='destination-out';k.fillStyle=e;k.fillRect(0,0,w,h*.2);
  return{sky:name,back:c,lid,mark:m,at:[w/2+(mx+mw/2-MID)*q-mw*f/2,foot-mh*f,mw*f,mh*f]};
}

/* ---- the cast ---- */
// What somebody stands on: a shadow, and a faint reflection in the polished floor.
const glass=new Map();
function mirror(c){
  let m=glass.get(c);if(m)return m;const z=.25,a=document.createElement('canvas'),k=a.getContext('2d');a.width=SIZE[0]*z;a.height=SIZE[1]*z;k.save();k.translate(0,a.height);k.scale(1,-1);k.filter='blur(2px)';k.drawImage(pic(c+'-laugh').el,0,(SIZE[1]-FOOT[1])*z,a.width,a.height);k.restore();
  k.globalCompositeOperation='destination-in';const g=k.createLinearGradient(0,0,0,a.height*.40);g.addColorStop(0,'#000');g.addColorStop(1,'rgba(0,0,0,0)');k.fillStyle=g;k.fillRect(0,0,a.width,a.height);
  const e=k.createLinearGradient(0,0,a.width,0);for(const[at,v]of[[.08,0],[.32,1],[.68,1],[.92,0]])e.addColorStop(at,`rgba(0,0,0,${v})`);k.fillStyle=e;k.fillRect(0,0,a.width,a.height);glass.set(c,a);return a;
}
const dark=(k,x,y,rx,ry,a)=>{const was=k.globalAlpha;k.globalAlpha=was*a;k.drawImage(spot('18,8,47',.55),x-rx,y-ry,2*rx,2*ry);k.globalAlpha=was};
// One of them. c: colour, face, x y (where the feet are), z (points for a pixel), up (off the floor), sq (squashed, or stretched below 0), lean, look [x,y], hands: [side, kind, across, height, turn, size, behind the body?] in widths of a body, lit (the spark on the fuse), t
function one(k,o){
  const{c,face,x,y,z,own=z,up=0,sq=0,lean=0,look=[0,0],hands=[],lit=1,t=0,ground=1}=o,near=clamp(1-up/(U*z*.9),0,1);
  if(ground>0){k.save();k.globalAlpha*=.20*ground*near*near;k.drawImage(mirror(c),x-FOOT[0]*z,y+up*.9,SIZE[0]*z,SIZE[1]*z);k.restore();dark(k,x,y,U*z*(.60-.14*(1-near)),U*z*.08,.66*ground*(.35+.65*near))}
  const hand=([side,kind,ax,ay,turn,big])=>{const e=sprite('glove-'+kind,own),r=150*z*big;k.save();k.translate(x+ax*U*z,y-up-ay*U*z);k.rotate(turn);k.scale(side,1);k.drawImage(e,-r,-r,2*r,2*r);k.restore()};
  for(const h of hands)if(h[6])hand(h);
  k.save();k.translate(x,y-up);k.transform(1,0,-lean,1,0,0);k.rotate(lean*.35);k.scale(z*(1+sq*.62),z*(1-sq));k.drawImage(sprite(c+'-'+face,own),-FOOT[0],-FOOT[1],...SIZE);
  if(face==='smile'){const d=sprite('pupil',own),l=Math.hypot(...look),f=l>1?1/l:1;for(const e of EYES)k.drawImage(d,e+look[0]*f*40+(1-Math.min(1,l))*11-PUPIL,EYE+look[1]*f*40-(1-Math.min(1,l))*5-PUPIL,PUPIL*2,PUPIL*2)}
  if(lit>0){const was=k.globalAlpha;k.globalAlpha=was*.55*lit;k.drawImage(spot('255,214,90',.5),TIP[0]-120,TIP[1]-120,240,240);k.globalAlpha=was;Town.spark(k,TIP[0],TIP[1],33*lit,t)}
  k.restore();for(const h of hands)if(!h[6])hand(h);
}
// Sparks that fall off a fuse. The same ones every time round, so nothing has to be remembered.
function embers(k,x,y,z,t,seed){for(let i=0;i<5;i++){const u=(t*.9+i*.2+seed)%1,r=Math.sin(i*91.7+seed*37+Math.floor(t*.9+i*.2+seed)*12.9),q=(1-u)*13*z,e=Math.min(1.500,q*.35);if(q<.8)continue;k.fillStyle=INK;k.fillRect(x+r*70*z*u-q/2-e,y+u*u*230*z-40*z*u-q/2-e,q+2*e,q+2*e);k.fillStyle=i&1?'#ffcf1f':'#fff3b0';k.fillRect(x+r*70*z*u-q/2,y+u*u*230*z-40*z*u-q/2,q,q)}}
// The way he goes: a flame that drags behind, in the colours of the ones on the board.
function flame(k,x,y,z,t){const f=1+.22*Math.sin(t*88);for(const[l,w,c]of[[560,150,INK],[515,126,'#ff5330'],[380,92,'#ffcf1f'],[220,52,'#fff']]){k.fillStyle=c;k.beginPath();k.moveTo(x-w*z,y-30*z);k.quadraticCurveTo(x-w*1.15*z,y+l*.42*z*f,x,y+l*z*f);k.quadraticCurveTo(x+w*1.15*z,y+l*.42*z*f,x+w*z,y-30*z);k.quadraticCurveTo(x,y-110*z,x-w*z,y-30*z);k.fill()}}
const wink=(t,every,off)=>{const u=(t+off)%every;return u<.045||(u>.125&&u<.17)?'half':u<.125?'shut':''};

const lift=fly=>clamp((fly-.21)/.79,0,1)**2*1330;   // how high he is at a moment of the take-off, for a size of 1
// Everybody, for one moment. o: x and what is said above, v (which colour you are), t (seconds; 0 keeps still), beat (of the tune), look (where you look), hop (how high you are after a tap), joy (how much that shows, 0 to 1),
// thud (1 when you land, and down to 0), pals (for each friend at: how long ago the last tap was, and joy), fly (0 on the floor, 1 gone), down (how far the town has dropped), dim (how much of the friends there is yet)
// Only on the website, where the town stays and you come back down: round (where they are in the round of nine seconds), shade (how much of your shadow there is), and for each friend own (site/page.js):
// cheer (0 to 1), up (how high, in your widths), dent (0 to 1), lean, face, look and mind (how much of that look counts). Without it they follow your take-off, and the scene is over with it
function cast(k,o){
  const{x,s,u,sides,high,v,t,beat,look,hop,joy,thud,pals,fly,down,dim,round=t,shade=1}=o,floor=stand(o),[me,a,b]=crew(v),z=u/U,calm=!t,bob=q=>calm?0:Math.sin((beat+q)*PI)**2,gone=fly>0,kick=ease(fly/.11);   // kick: how far the take-off has changed everybody's pose
  // Now and then you wave and hop twice, and the friends join in: a round of nine seconds. between: from one moment of it to another, eased
  const T=calm?1:round%9,between=(a,b,i=.2,o=i)=>ease((T-a)/i)*(1-ease((T-b)/o)),mood=(g,lid)=>g>.6?'laugh':g>.2?'half':lid&&!calm?lid:'smile';
  if(!small.size)jobs=[[me,z],[a,z*F],[b,z*F]].flatMap(([c,q])=>[...FACES.map(f=>[c+'-'+f,q]),['glove-open',q],['glove-paw',q],['pupil',q]]);if(jobs.length)sprite(...jobs.shift());
  /* the friends, a step behind */
  k.globalAlpha=dim;
  for(const[i,c,off]of[[0,a,.35],[1,b,.6]]){
    if(!sides[i])continue;const side=i?1:-1,{at,joy,own}=pals[i],cheer=own?own.cheer:kick,hit=!calm&&at<.64,n=bob(off),go=1.35+off*.5,wag=w=>Math.sin(t*w+side),q=calm?0:own?lerp(wag(11),wag(17),cheer):wag(gone?17:11),
      // how high: after a tap, in the wave and at the take-off. Whatever is highest counts, so that one hop runs into the next
      most=k=>Math.min(k,high[i]),idle=calm?0:Math.max(hit?most(.21)*hump(at/.46):0,most(.15)*hump((T-go)/.42)),rise=own?Math.max(Math.min(own.up,high[i]),idle*(1-cheer)):gone?Math.max(most(.15)*Math.abs(Math.sin(Math.max(0,fly*5.6-i*.45))),idle*(1-kick)):idle,dent=(calm?0:Math.max(hit?hump((at-.46)/.18):0,hump((T-go-.42)/.18))*(1-cheer))+(own?own.dent:0),
      glad=Math.max(own?0:kick,joy,calm?0:between(1.2+off*.4,3+off*.3),calm||i?0:between(6.1,7.3)),raise=calm?0:Math.max(own?ease(cheer):kick,ease(joy),between(1.3+off*.5,3+off*.3,.3,.35)),turn=(-.10+.34*q)*raise,eyes=[-side*.55+.25*Math.sin(t*.7+off*9),.12];
    one(k,{c,face:hit&&at<.5?'laugh':own&&own.face||mood(glad,wink(t,3.7+off,off*3)),x:x+side*sides[i],y:floor+down-BACK*u,z:z*F,own:z*F,up:rise*u,sq:.032*n-.3*rise+.11*dent*(1-clamp(rise*12,0,1)),lean:side*(.015-.02*n)+(own?own.lean:0),look:own?mix(eyes,own.look,own.mind):mix(eyes,[0,-.8],kick),t,lit:calm?.8:.72+.2*Math.sin(t*9+off*20),ground:own?1:1-fly,
      hands:[[-side,'open',-.30,lerp(.78,1.47,raise)+.03*n,turn,.92,true],[side,'paw',side*.43,.36+.03*n,0,.88]]});
  }
  k.globalAlpha=1;
  /* you */
  const n=bob(0),J=ease(joy),wave=between(.5,2.9,.35,.4),off=clamp((fly-.21)/.79,0,1),jump=calm?0:(hump((T-1.15)/.46)+.55*hump((T-1.68)/.38))*(1-kick),land=calm?0:(.6*hump((T-1.61)/.16)+hump((T-2.06)/.18))*(1-kick),
    air=hop*46*s+jump*u*.17+lift(fly)*s,Z=z*(1+off*.10),q=calm?.35:Math.sin(t*12.500),y=floor+down*(gone?.25:1),X=x+(gone?Math.sin(t*70)*1.500*s:0),
    sq=.21*ease(fly/.10)*(1-ease((fly-.19)/.10))-.17*ease(off*3)+(1-kick)*(.036*n*(1-J)-.07*J*clamp(hop*4,0,1)+.14*hump(thud)-.05*jump+.10*land),
    // each hand: across, height, turn, size. As it is, with both hands up after a tap, and on the way up
    l=mix(mix([lerp(-.60,-.57,wave),lerp(.44,1.44,wave)+.035*n+jump*.05,(-.34+.36*q)*wave,1.02],[-.70,1.35,-.42,1],J),[-.62,lerp(.34,.27,off),-.9*off,1],kick),
    r=mix(mix([.61,.45+.045*bob(.18),0,.98],[.72,1.31,.42,1],J),[.50+.20*hump(ease(off*2.4)),lerp(.38,1.53,ease(off*2.4)),.1,1.02],kick);
  if(off>0)flame(k,X,y-air,Z,t);
  one(k,{c:me,face:gone?fly<.03?'half':fly<.20?'shut':'wow':hop>.02||joy>.5?'wow':mood(between(1.1,2.7,.2,.25),wink(t,3.9,0)),x:X,y,z:Z,own:z,up:air,sq,lean:calm?0:(1-kick)*(.022*Math.sin(beat*PI/2)+.03*wave*q*.5),look:gone?mix(look,[0,-1],kick):calm?[0,0]:look,t,lit:1,ground:shade*(1-Math.min(1,fly*3)),
    hands:[[-1,(kick>.5||J>.4||wave>.45)?'open':'paw',...l],[1,J>.4&&kick<.5?'open':'paw',...r]]});
  if(!calm)embers(k,X+TIP[0]*Z,y-air+TIP[1]*Z*(1-sq),Z,t,.3);
}
return{pic,sky,ready,missing,again,plan,build,cast,hit,lift};
})();

const CODE='.^>v<|-*+@=!MXP',ANG=[0,-PI/2,0,PI/2,PI,PI/2,0,0,0,0,0,PI/2,0,0,0],PAIRS=['#9b5cff','#ff9500','#b6ff3d','#39c8ff','#ff5b86','#fff9ee','#17a56e','#ffcf1f'];   // PAIRS: portals and twins that belong together share a colour. Keys and their locks take them from the other end
const KEYS=[7,3,4,5,0,2,1,6].map(i=>PAIRS[i]),ODD=['hop','echo','lob','dial','paint'];   // ODD: arrows that do something besides firing
const clamp=(v,a,b)=>v<a?a:v>b?b:v,lerp=(a,b,t)=>a+(b-a)*t,rand=(a,b)=>a+Math.random()*(b-a),pick=a=>a[Math.random()*a.length|0];
const INK='#170b3b',PAPER='#fff9ee',SUN='#ffcf1f',LOGO=['Fizz','lings'];let logoFit=1;   // the name, one word on each line. Longer words are set smaller, to stay on the burst
const rgb=h=>[1,3,5].map(i=>parseInt(h.slice(i,i+2),16)),COAL=['#4a3a86','#2a1d58'];
const LOOK={
blocks:{shape:'block',ink:INK,hue:['#ff5330 #b92708','#ffcf1f #cf8a00','#2bd990 #0b8a57','#ff8ad6 #c23f97','#fff9ee #b9a9dc','#39c8ff #0d7fb0'],heat:'#2438d0 #5b27c4 #b01aa0 #e8194f #ff4a1c #ff9500 #ffd21f'},
caps:{shape:'cap',ink:'#0c2430',hue:['#ff4d3d #a81f12','#ffc928 #b97a00','#2fd097 #0a7a4d','#ff7fc8 #b8347f','#f8f3e6 #a89c86','#54cdf8 #0c749f'],heat:'#0c5a70 #2b4a96 #7a2a96 #c41f62 #f0452a #ff9500 #ffd21f'},
sweets:{shape:'round',ink:'#4d1240',hue:['#ff6474 #c02c48','#ffdb5c #d79a1e','#6fe6a8 #2a9e68','#ffa9e4 #d060ac','#ffffff #d3b6d6','#7fdcff #3b9cc9'],heat:'#d4487f #e04274 #ec4a5e #f65c44 #ff7f30 #ffa31f #ffd84a'},
lantern:{shape:'lantern',ink:'#160b2e',hue:['#ff5a3c #b32414','#ffb52e #bd7000','#3fcf9a #10805a','#ff84ad #bf3d6c','#ffeccb #c0986a','#5fcaff #1b7fb5'],heat:'#241a5c #45195f #731c55 #a62342 #dd4a26 #ff8e1f #ffcf4a'},
midnight:{shape:'block',ink:'#080618',glow:true,hue:['#33204f #1b1032','#3a3218 #1f1a0a','#143a37 #0a201e','#421f45 #25102a','#34345c #1b1b36','#133a55 #0a2032'],arrow:['#ff6a4a','#ffd23c','#3df0ab','#ff9be4','#f4f1ff','#5fd6ff'],heat:'#101a4a #2a1a66 #5a1a70 #a01c5a #dd3a30 #ff8a1a #ffcf3a'},
goldleaf:{shape:'block',ink:'#3a1c05',rim:'#ffd45e',hue:['#d9303c #8c1420','#f0a51c #a86a00','#17a56e #086041','#c25ad8 #7a2a90','#fff4dc #c9a765','#2f9fe0 #125f94'],heat:'#5a1238 #7c1440 #a01c40 #c8322c #ec6a1c #ffa31f #ffdc5a'}};
let skin=LOOK.blocks,skinId='blocks',HUE,BIT,HEAT,POP='burst';   // BIT colours the little cubes: dark tiles throw bright ones
const mix=(a,b,t)=>a.map((v,i)=>v+(b[i]-v)*t),css=c=>`rgb(${c.map(v=>v|0)})`,WHITE=[255,255,255];
let ac=null,out=null,bus,rev,hiss=null,muted=false,volume=1,noteAt=0,tickAt=0;const B={};
function mk(name,dur,fn){
  const n=Math.ceil(dur*ac.sampleRate),b=ac.createBuffer(1,n,ac.sampleRate),d=b.getChannelData(0),dt=1/ac.sampleRate;
  for(let i=0;i<n;i++)d[i]=fn(i*dt,dt)*Math.min(1,(dur-i*dt)/.004);B[name]=b;
}
function initAudio(C=window.AudioContext||window.webkitAudioContext){
  try{ac=typeof C==='function'?new C({latencyHint:'interactive'}):C||null}catch(e){ac=null}if(!ac)return;   // no sound in this browser: the game plays on without it
  const E=Math.exp,S=Math.sin,no=()=>Math.random()*2-1,comp=ac.createDynamicsCompressor();
  comp.threshold.value=-15;comp.knee.value=10;comp.ratio.value=9;comp.attack.value=.002;comp.release.value=.13;
  out=ac.createGain();out.gain.value=volume;out.connect(ac.destination);   // everything passes through here, the music too: this is the volume slider
  bus=ac.createGain();bus.gain.value=muted?0:.74;bus.connect(comp);comp.connect(out);
  // pluck: a kalimba-like C5 that every rising note is pitched from
  mk('pluck',.7,t=>S(TAU*523.25*t)*E(-t/.17)*.62+S(TAU*523.25*3.93*t)*E(-t/.05)*.2+S(TAU*523.25*9.1*t)*E(-t/.014)*.09+no()*E(-t/.0018)*.16);
  mk('blip',.24,t=>S(TAU*523.25*t)*E(-t/.075)*.62+S(TAU*523.25*3.93*t)*E(-t/.03)*.2+no()*E(-t/.0018)*.12);
  {let p=0;mk('pop',.1,(t,d)=>{p+=TAU*(360+980*(1-E(-t/.014)))*d;return S(p)*E(-t/.02)*.8+no()*E(-t/.0022)*.4})}
  mk('tick',.03,t=>S(TAU*2300*t)*E(-t/.005)*.5+S(TAU*3720*t)*E(-t/.0034)*.35+no()*E(-t/.0009)*.35);
  {let p=0;mk('thump',.32,(t,d)=>{p+=TAU*(58+165*E(-t/.032))*d;return Math.tanh(1.7*(S(p)*E(-t/.085)+no()*E(-t/.002)*.25))*.8})}
  {let p=0,lp=0,m=0;mk('boom',1.7,(t,d)=>{p+=TAU*(33+125*E(-t/.06))*d;m+=TAU*(150+330*E(-t/.045))*d;lp+=(no()-lp)*(.5*E(-t/.11)+.018);return Math.tanh(1.9*(S(p)*E(-t/.44)+lp*E(-t/.32)*1.5+S(m)*E(-t/.15)*.55+no()*E(-t/.011)*.8))*.92})}
  {let p=0,lp=0;mk('swell',.7,(t,d)=>{const u=t/.7;p+=TAU*(170+620*u*u)*d;lp+=(no()-lp)*(.03+.5*u*u);return lp*u*u*u*1.3+S(p)*u*u*.2})}
  mk('coin',.4,t=>S(TAU*1567.98*t)*E(-t/.16)*.4+S(TAU*3151*t)*E(-t/.09)*.24+S(TAU*4327*t)*E(-t/.06)*.17+S(TAU*6380*t)*E(-t/.03)*.1);
  mk('ratchet',.07,t=>{const c=u=>u<0?0:S(TAU*940*u)*E(-u/.006)*.6+S(TAU*2650*u)*E(-u/.0022)*.4+no()*E(-u/.0008)*.3;return c(t)+c(t-.026)*.8});
  {let lo=0,bd=0;mk('whiff',.26,t=>{const f=.05+.36*E(-t/.08);lo+=f*bd;bd+=f*(no()-lo-.5*bd);return bd*S(PI*Math.min(1,t/.26))*.5})}
  {let p=0;mk('boing',.8,(t,d)=>{p+=TAU*(148+78*E(-t/.3)*S(TAU*10.500*t))*d;return(S(p)+.42*S(2*p)+.2*S(3*p))*E(-t/.27)*.5})}
  {let p=0;mk('zap',.2,(t,d)=>{p+=TAU*(170+2500*E(-t/.045))*d;return(Math.sign(S(p))*E(-t/.05)*.3+no()*E(-t/.028)*.6)*.9})}
  {let p=0;mk('drop',.42,(t,d)=>{p+=TAU*(1500-2300*t)*d;return S(p)*.3*Math.min(1,t/.03)})}
  mk('crack',.18,t=>no()*E(-t/.012)*.85+S(TAU*185*t)*E(-t/.05)*.75+no()*E(-Math.abs(t-.036)/.006)*.4);
  mk('shatter',.8,t=>{let y=0;for(const[f,a,q]of[[3120,0,.1],[4210,.012,.08],[5330,.03,.07],[2380,.045,.13],[6100,.06,.05]])if(t>a)y+=S(TAU*f*t)*E(-(t-a)/q);return y*.15+no()*E(-t/.03)*.45});
  mk('clang',.5,t=>(S(TAU*1180*t)*E(-t/.09)*.4+S(TAU*2710*t)*E(-t/.06)*.3+S(TAU*4130*t)*E(-t/.035)*.2+no()*E(-t/.002)*.35));
  mk('latch',.22,t=>{const c=u=>u<0?0:S(TAU*620*u)*E(-u/.012)*.6+S(TAU*1930*u)*E(-u/.006)*.45+no()*E(-u/.0012)*.35;return c(t)+c(t-.07)*.9});
  {let lo=0,bd=0,p=0;mk('splat',.28,(t,d)=>{const f=.09+.3*E(-t/.03);lo+=f*bd;bd+=f*(no()-lo-.35*bd);p+=TAU*(210+260*E(-t/.02))*d;return bd*E(-t/.05)*.8+S(p)*E(-t/.045)*.5})}
  // a tape that is wound back: a chatter that rises quickly, with a flutter on it
  {let p=0,q=0,lo=0;mk('rewind',.95,(t,d)=>{const u=t/.95,f=(620+1500*u)*(1+.09*S(TAU*31*t)+.05*S(TAU*13*t));p+=TAU*f*d;q+=TAU*f*1.51*d;lo+=(no()-lo)*.35;const a=Math.min(1,t/.05)*Math.min(1,(1-u)/.12)*(.55+.45*S(TAU*24*t));return a*(S(p+1.6*S(q))*.26+lo*.2)})}
  mk('noise',1.5,()=>no()*.7);
  const n=ac.sampleRate*1.1|0,ir=ac.createBuffer(2,n,ac.sampleRate);
  for(let c=0;c<2;c++){const d=ir.getChannelData(c);for(let i=0;i<n;i++)d[i]=no()*E(-i/ac.sampleRate/.26)}
  rev=ac.createConvolver();rev.buffer=ir;const w=ac.createGain();w.gain.value=.5;rev.connect(w);w.connect(bus);
}
const live=()=>ac&&!muted&&ac.state==='running';
function play(name,vol=1,rate=1,at=0,wet=0){
  if(!live())return;const s=ac.createBufferSource(),v=ac.createGain();s.buffer=B[name];s.playbackRate.value=rate;v.gain.value=vol;s.connect(v);v.connect(bus);
  if(wet){const w=ac.createGain();w.gain.value=wet;v.connect(w);w.connect(rev)}
  s.start(ac.currentTime+at);
}
const MAJ=[0,2,4,5,7,9,11],PEN=[0,2,4,7,9];
function note(n,vol,of=N){
  if(of<=40){
    const step=39/(of-1),sc=step>=1.9?PEN:MAJ,want=n*step;let best=0;
    for(let o=0;o<4;o++)for(const k of sc)if(Math.abs(o*12+k-want)<=Math.abs(best-want))best=o*12+k;
    return play('pluck',vol,2**((best-12)/12),0,.3);
  }
  const p=PEN[n%5],c=lerp(13,31,n/of);
  for(let k=0;k<5;k++){const q=p+12*k,w=Math.exp(-(((q-c)/11)**2));if(w>.12)play('blip',vol*w*.8,2**((q-12)/12))}
}
const rr=(k,x,y,w,h,r)=>{k.beginPath();k.roundRect(x,y,w,h,r)};
function block(k,s,v,l=skin){
  const[f,e]=l.hue===skin.hue?HUE[v]:l.hue[v>4?(v===9?5:4):v-1].split(' '),r=s*.41,d=s*.11,o=Math.max(1,s*.05),q=s*(l.shape==='round'?.3:.17),y=-r-d/2,ink=l.ink,disc=(ry,rr,c)=>{k.fillStyle=c;k.beginPath();k.arc(0,ry,rr,0,TAU);k.fill()},teeth=(ry,rr,c)=>{k.fillStyle=c;k.beginPath();for(let i=0;i<36;i++){const a=i*PI/18,m=i%2?rr*.9:rr;k.lineTo(Math.cos(a)*m,ry+Math.sin(a)*m)}k.closePath();k.fill()};
  if(l.shape==='cap'){teeth(d/2,r*1.08+o,ink);teeth(-d/2,r*1.08+o,ink);teeth(d/2,r*1.08,e);teeth(-d/2,r*1.08,f);disc(-d/2,r*.84,'rgba(0,0,0,.13)');disc(-d/2,r*.79,f);k.strokeStyle='rgba(255,255,255,.55)';k.lineWidth=s*.05;k.lineCap='round';k.beginPath();k.arc(0,-d/2,r*.7,PI*1.12,PI*1.6);k.stroke();return}
  if(l.shape==='lantern'){
    k.fillStyle=ink;rr(k,-r*.5-o,y-s*.07-o,r+2*o,2*r+d+s*.14+2*o,s*.07);k.fill();rr(k,-r-o,y-o,2*r+2*o,2*r+d+2*o,s*.27+o);k.fill();
    k.fillStyle='#ffcf6a';rr(k,-r*.5,y-s*.07,r,s*.1,s*.03);k.fill();rr(k,-r*.5,y+2*r+d-s*.03,r,s*.1,s*.03);k.fill();
    k.fillStyle=e;rr(k,-r,y,2*r,2*r+d,s*.27);k.fill();k.fillStyle=f;rr(k,-r,y,2*r,2*r,s*.27);k.fill();
    k.save();rr(k,-r,y,2*r,2*r,s*.27);k.clip();k.strokeStyle='rgba(60,10,0,.2)';k.lineWidth=s*.022;for(let i=1;i<6;i++){k.beginPath();k.ellipse(0,y+i*r/3,r*1.1,s*.03,0,0,PI);k.stroke()}const g2=k.createRadialGradient(0,y+r,s*.05,0,y+r,r);g2.addColorStop(0,'rgba(255,246,200,.6)');g2.addColorStop(1,'rgba(255,246,200,0)');k.fillStyle=g2;k.fillRect(-r,y,2*r,2*r);k.restore();return}
  k.fillStyle=ink;rr(k,-r-o,y-o,2*r+2*o,2*r+d+2*o,q+o);k.fill();
  k.fillStyle=e;rr(k,-r,y,2*r,2*r+d,q);k.fill();
  k.fillStyle=l.rim||f;rr(k,-r,y,2*r,2*r,q);k.fill();
  if(l.rim){k.fillStyle=f;rr(k,-r+s*.065,y+s*.065,2*r-s*.13,2*r-s*.13,q*.7);k.fill()}
  if(l.glow){k.strokeStyle=l.arrow[v>4?(v===9?5:4):v-1];k.lineWidth=s*.045;rr(k,-r+s*.04,y+s*.04,2*r-s*.08,2*r-s*.08,q*.8);k.stroke();return}
  if(l.shape==='round'){k.fillStyle='rgba(255,255,255,.6)';k.beginPath();k.ellipse(-s*.13,y+s*.16,s*.15,s*.075,-.35,0,TAU);k.fill();k.fillStyle='rgba(255,255,255,.28)';k.beginPath();k.ellipse(0,y+r*1.55,r*.7,r*.28,0,0,PI);k.fill()}
  else{k.fillStyle='rgba(255,255,255,.42)';rr(k,-r+s*.09,y+s*.045,2*r-s*.18,s*.065,s*.033);k.fill()}
}
function glyph(k,s,two,four,c=skin.ink){
  if(four){k.save();k.fillStyle=k.strokeStyle=c;k.lineJoin='round';k.lineWidth=s*.045;for(let i=0;i<4;i++){k.beginPath();[[.285,0],[.165,-.115],[.165,-.04],[0,-.04],[0,.04],[.165,.04],[.165,.115]].forEach(([x,y])=>k.lineTo(x*s,y*s));k.closePath();k.fill();k.stroke();k.rotate(PI/2)}k.restore();return}
  k.fillStyle=k.strokeStyle=c;k.lineJoin='round';k.lineWidth=s*.07;k.beginPath();
  (two?[[-.26,0],[-.1,-.16],[-.1,-.05],[.1,-.05],[.1,-.16],[.26,0],[.1,.16],[.1,.05],[-.1,.05],[-.1,.16]]:[[-.21,-.055],[.01,-.055],[.01,-.18],[.23,0],[.01,.18],[.01,.055],[-.21,.055]]).forEach(([x,y],i)=>i?k.lineTo(x*s,y*s):k.moveTo(x*s,y*s));
  k.closePath();k.fill();k.stroke();
}
function bomb(k,s){
  const r=s*.37,o=Math.max(1,s*.05);k.lineCap='round';
  k.strokeStyle=INK;k.lineWidth=s*.17;k.beginPath();k.moveTo(s*.14,-s*.26);k.quadraticCurveTo(s*.2,-s*.44,s*.35,-s*.39);k.stroke();
  k.strokeStyle='#e9b872';k.lineWidth=s*.08;k.stroke();
  k.fillStyle=INK;k.beginPath();k.arc(0,s*.04,r+o,0,TAU);k.fill();
  k.fillStyle=HUE[7][1];k.beginPath();k.arc(0,s*.04,r,0,TAU);k.fill();
  k.save();k.clip();k.fillStyle=HUE[7][0];k.beginPath();k.arc(-s*.07,-s*.05,r*.95,0,TAU);k.fill();k.restore();
  k.fillStyle='rgba(255,255,255,.85)';k.beginPath();k.ellipse(-s*.15,-s*.12,s*.09,s*.055,-.7,0,TAU);k.fill();
  k.fillStyle=INK;rr(k,s*.04,-s*.36,s*.2,s*.12,s*.03);k.fill();
}
function shell(k,s){
  const ring=(o,i,c)=>{k.fillStyle=c;k.beginPath();k.roundRect(-s*o,-s*(o+.03),2*s*o,2*s*o+s*.05,s*.2);k.roundRect(-s*i,-s*(i+.055),2*s*i,2*s*i,s*.1);k.fill('evenodd')};
  ring(.5,.265,INK);ring(.455,.305,'#8e84b4');k.save();k.beginPath();k.rect(-s,-s,2*s,s*1.32);k.clip();ring(.455,.305,'#bdb5da');k.restore();
  for(const[x,y]of[[-.375,-.4],[.375,-.4],[-.375,.35],[.375,.35]]){k.fillStyle=INK;k.beginPath();k.arc(x*s,y*s,s*.062,0,TAU);k.fill();k.fillStyle='#fff9ee';k.beginPath();k.arc(x*s,y*s,s*.034,0,TAU);k.fill()}
}
function rocket(k,s){
  k.lineJoin='round';k.strokeStyle=INK;k.lineWidth=s*.09;const p=(c,q)=>{k.fillStyle=c;k.beginPath();q.forEach(([x,y],i)=>i?k.lineTo(x*s,y*s):k.moveTo(x*s,y*s));k.closePath();k.stroke();k.fill()};
  p('#ffcf1f',[[-.06,-.25],[.06,-.25],[.1,0],[.06,.25],[-.06,.25],[-.1,0]]);p('#ff5330',[[-.38,0],[-.17,-.15],[.17,-.15],[.38,0],[.17,.15],[-.17,.15]]);p('#fff9ee',[[-.07,-.15],[.07,-.15],[.07,.15],[-.07,.15]]);
}
function magnet(k,s){
  const arc=(w,c)=>{k.strokeStyle=c;k.lineWidth=w*s;k.lineCap='butt';k.beginPath();k.moveTo(-.17*s,-.24*s);k.lineTo(-.17*s,.03*s);k.arc(0,.03*s,.17*s,PI,0,true);k.lineTo(.17*s,-.24*s);k.stroke()};
  arc(.24,INK);arc(.15,'#ff5330');k.fillStyle=INK;for(const x of[-.17,.17])k.fillRect((x-.12)*s,-.31*s,.24*s,.15*s);k.fillStyle='#fff9ee';for(const x of[-.17,.17])k.fillRect((x-.075)*s,-.275*s,.15*s,.08*s);
}
function corners(k,s,c){k.save();k.rotate(PI/4);k.scale(1.22,1.22);glyph(k,s,true,true,c);k.restore()}
function parrot(k,s){
  const p=(c,w,f)=>{k.beginPath();f();k.lineJoin='round';k.strokeStyle=INK;k.lineWidth=s*w;k.stroke();k.fillStyle=c;k.fill()},dot=(x,y,r,c)=>{k.fillStyle=c;k.beginPath();k.arc(x*s,y*s,r*s,0,TAU);k.fill()};
  p('#ff5330',.09,()=>{for(const[x,y,r]of[[-.17,-.2,.075],[-.06,-.27,.085],[.06,-.24,.07]]){k.moveTo((x+r)*s,y*s);k.arc(x*s,y*s,r*s,0,TAU)}});p('#2bd990',.09,()=>k.arc(-.05*s,.02*s,.235*s,0,TAU));
  p('#ffcf1f',.075,()=>{k.moveTo(.06*s,-.1*s);k.quadraticCurveTo(.36*s,-.12*s,.3*s,.2*s);k.quadraticCurveTo(.2*s,.1*s,.06*s,.12*s);k.closePath()});dot(-.07,-.05,.1,'#fff9ee');dot(-.045,-.05,.055,INK);
}
function odd(k,s,v,what,ink){
  const disc=(x,y,r,c)=>{k.fillStyle=c;k.beginPath();k.arc(x*s,y*s,r*s,0,TAU);k.fill()},head=(x,w,h)=>{k.beginPath();k.moveTo((x-w)*s,-h*s);k.lineTo(x*s,0);k.lineTo((x-w)*s,h*s);k.closePath();k.lineJoin='round';k.lineWidth=s*.055;k.fill();k.stroke()};
  k.save();k.translate(0,-s*.055);
  if(what==='paint')for(const[g,c]of[[.045,INK],[0,PAPER]]){for(const[x,y,r]of[[0,0,.25],[-.23,-.13,.1],[.2,-.2,.115],[.26,.08,.09],[-.2,.17,.11],[.02,-.28,.08]])disc(x,y,r+g,c);k.fillStyle=c;for(const[x,w,h]of[[-.08,.09,.36],[.11,.075,.31]]){rr(k,(x-w/2-g)*s,0,(w+2*g)*s,(h+g)*s,(w/2+g)*s);k.fill()}}
  if(what==='dial'){const cog=(r,c)=>{k.fillStyle=c;k.beginPath();for(let i=0;i<40;i++){const a=(i+.5)*PI/20,m=i%4<2?r:r-.06;k.lineTo(Math.cos(a)*m*s,Math.sin(a)*m*s)}k.closePath();k.fill()};cog(.395,INK);cog(.35,SUN);disc(0,0,.245,INK);disc(0,0,.215,PAPER)}
  k.save();k.rotate(ANG[v]);k.fillStyle=k.strokeStyle=what==='paint'||what==='dial'?INK:ink;
  if(what==='echo'){head(-.01,.23,.18);head(.25,.23,.18)}
  else if(what==='lob'){head(.34,.15,.15);disc(-.08,0,.225,ink===INK?INK:PAPER);disc(-.08,0,.19,INK);k.rotate(-ANG[v]);const[x,y]=[-.08*DX[v-1]*1,-.08*DY[v-1]*1];disc(x,y,.165,COAL[0]);disc(x-.05,y-.06,.045,'#fff')}
  else glyph(k,s*(what==='dial'?.74:what==='hop'?.94:.86),false,false,what==='paint'||what==='dial'?INK:ink);
  k.restore();
  if(what==='hop')for(const x of[-.22,.22]){disc(x,-.385,.19,INK);disc(x,-.385,.145,'#2bd990');disc(x,-.4,.1,'#fff');disc(x*.93,-.39,.055,INK)}
  k.restore();
}
function plate(k,s){
  k.fillStyle=INK;rr(k,-s*.51,-s*.6,s*1.02,s*.27,s*.1);k.fill();k.fillStyle='#7d8bb5';rr(k,-s*.46,-s*.55,s*.92,s*.17,s*.06);k.fill();k.fillStyle='#dfe6fb';rr(k,-s*.46,-s*.55,s*.92,s*.1,s*.05);k.fill();for(const x of[-.36,.36]){k.fillStyle=INK;k.beginPath();k.arc(x*s,-s*.47,s*.034,0,TAU);k.fill()}
}
function padlock(k,s,c){   // about as tall as s
  k.lineCap='butt';for(const[w,q]of[[.3,INK],[.13,'#dfe6fb']]){k.strokeStyle=q;k.lineWidth=s*w;k.beginPath();k.moveTo(-s*.2,s*.02);k.lineTo(-s*.2,-s*.14);k.arc(0,-s*.14,s*.2,PI,0);k.lineTo(s*.2,s*.02);k.stroke()}
  k.fillStyle=INK;rr(k,-s*.42,-s*.1,s*.84,s*.6,s*.14);k.fill();k.fillStyle=c;rr(k,-s*.34,-s*.02,s*.68,s*.44,s*.09);k.fill();k.fillStyle=INK;k.beginPath();k.arc(0,s*.15,s*.075,0,TAU);k.fill();k.fillRect(-s*.035,s*.16,s*.07,s*.14);
}
function keyhead(k,s,c){   // a key on a disc in its colour
  k.fillStyle=INK;k.beginPath();k.arc(0,0,s*.56,0,TAU);k.fill();k.fillStyle=c;k.beginPath();k.arc(0,0,s*.45,0,TAU);k.fill();k.save();k.rotate(-.7);k.strokeStyle=k.fillStyle=INK;k.lineWidth=s*.12;k.beginPath();k.arc(-s*.15,0,s*.13,0,TAU);k.stroke();k.fillRect(-s*.03,-s*.06,s*.37,s*.12);k.fillRect(s*.14,0,s*.08,s*.17);k.fillRect(s*.26,0,s*.08,s*.14);k.restore();
}
function fan(k,s,d,spin){   // blades in a ring, and an arrow on the side it blows to
  const disc=(r,c)=>{k.fillStyle=c;k.beginPath();k.arc(0,0,r*s,0,TAU);k.fill()};disc(.47,INK);disc(.41,'#8fd3f5');disc(.34,INK);k.save();k.rotate(spin);for(let i=0;i<3;i++){k.rotate(TAU/3);k.fillStyle=PAPER;k.beginPath();k.ellipse(s*.165,s*.03,s*.145,s*.085,.35,0,TAU);k.fill()}k.restore();disc(.08,SUN);
  k.save();k.rotate(d*PI/2-PI/2);k.fillStyle=SUN;k.strokeStyle=INK;k.lineJoin='round';k.lineWidth=s*.08;k.beginPath();k.moveTo(s*.3,-s*.17);k.lineTo(s*.55,0);k.lineTo(s*.3,s*.17);k.closePath();k.stroke();k.fill();k.restore();
}
function rims(k,x,y,X,Y,run){
  k.lineCap='round';
  for(const[c,l]of[[PAIRS[3],[[x,y+9,x,Y-9],[X,y+9,X,Y-9]]],[PAIRS[1],[[x+9,y,X-9,y],[x+9,Y,X-9,Y]]]])for(const[a,b,p,q]of l){for(const[w,s,d]of[[9,INK,[]],[4.5,c,[]],[4.5,PAPER,[.1,15]]]){k.strokeStyle=s;k.lineWidth=w;k.setLineDash(d);k.lineDashOffset=run;k.beginPath();k.moveTo(a,b);k.lineTo(p,q);k.stroke()}k.setLineDash([])}
}
function ice(k,s){
  k.fillStyle=INK;rr(k,-s*.5,-s*.53,s,s*1.04,s*.2);k.fill();k.fillStyle='#8fd3f5';rr(k,-s*.455,-s*.485,s*.91,s*.95,s*.17);k.fill();k.fillStyle='#d3f3ff';rr(k,-s*.455,-s*.485,s*.91,s*.83,s*.17);k.fill();
  k.strokeStyle='#fff';k.lineCap='round';k.lineWidth=s*.06;for(const[a,b,c,d]of[[-.33,-.16,-.12,-.37],[-.33,.02,-.24,-.07],[.33,.1,.14,.29]]){k.beginPath();k.moveTo(a*s,b*s);k.lineTo(c*s,d*s);k.stroke()}
}
function icon(k,kind,s){
  if(kind==='undo'){k.save();k.translate(-s*.01,0);rewindSign(k,s*1.12,'#39c8ff');k.restore();return}
  if(kind==='bomb'){k.save();k.translate(-s*.02,s*.03);bomb(k,s*1.12);k.restore();return}
  k.lineJoin=k.lineCap='round';k.strokeStyle=INK;
  if(kind==='spot'){
    k.lineWidth=s*.24;k.beginPath();k.moveTo(s*.14,s*.14);k.lineTo(s*.36,s*.36);k.stroke();k.strokeStyle='#ff5330';k.lineWidth=s*.12;k.stroke();
    k.fillStyle=INK;k.beginPath();k.arc(-s*.09,-s*.09,s*.35,0,TAU);k.fill();k.fillStyle=SUN;k.beginPath();k.arc(-s*.09,-s*.09,s*.295,0,TAU);k.fill();k.fillStyle='#e9f7ff';k.beginPath();k.arc(-s*.09,-s*.09,s*.215,0,TAU);k.fill();
    k.fillStyle=INK;k.beginPath();k.arc(-s*.04,-s*.07,s*.1,0,TAU);k.fill();k.fillStyle='#fff';k.beginPath();k.arc(-s*.075,-s*.105,s*.036,0,TAU);k.fill();return}
  if(kind==='turn'){   // a tile with an arrow sweeping round its corner. All the ink goes down first, so no line cuts the arrow in two
    k.save();k.scale(1.15,1.15);k.save();k.translate(-s*.08,s*.1);k.rotate(-.2);
    for(const[w,r,c]of[[.27,.13,INK],[.215,.09,'#2bd990']]){k.fillStyle=c;rr(k,-s*w,-s*w,2*s*w,2*s*w,s*r);k.fill()}
    k.fillStyle=INK;k.lineWidth=s*.03;k.beginPath();for(const[x,y]of[[0,-.15],[.13,-.01],[.05,-.01],[.05,.14],[-.05,.14],[-.05,-.01],[-.13,-.01]])k.lineTo(x*s,y*s);k.closePath();k.fill();k.stroke();k.restore();
    const r=s*.385,x=-s*.03,y=s*.05,a=-PI*.1,ex=x+r*Math.cos(a),ey=y+r*Math.sin(a),head=()=>{k.beginPath();for(const[u,v]of[[.13,0],[0,.19],[-.13,0]])k.lineTo(ex+(u*Math.cos(a)-v*Math.sin(a))*s,ey+(u*Math.sin(a)+v*Math.cos(a))*s);k.closePath()};
    for(const[c,w,h]of[[INK,.19,.11],['#ff5330',.09,0]]){k.strokeStyle=k.fillStyle=c;k.lineWidth=s*w;k.beginPath();k.arc(x,y,r,-PI*.62,a);k.stroke();head();k.fill();if(h){k.lineWidth=s*h;k.stroke()}}
    k.restore();return}
  if(kind==='zap'){k.beginPath();[[.1,-.46],[-.3,.08],[-.05,.08],[-.13,.46],[.3,-.12],[.04,-.12]].forEach(([x,y])=>k.lineTo(x*s,y*s));k.closePath();k.lineWidth=s*.17;k.stroke();k.fillStyle=SUN;k.fill();return}
  k.font=`400 ${s*.56}px "Bowlby One",Impact,sans-serif`;k.textAlign='center';k.textBaseline='alphabetic';k.lineWidth=s*.15;k.strokeText('+1',0,s*.2);k.fillStyle='#ff5330';k.fillText('+1',0,s*.2);
}
function eyes(k,s,lx,ly,wide){
  const r=s*(wide?.17:.135),y=-s*.09;
  for(const x of[-.18,.18]){k.fillStyle=INK;k.beginPath();k.arc(x*s,y,r+s*.045,0,TAU);k.fill();k.fillStyle='#fff';k.beginPath();k.arc(x*s,y,r,0,TAU);k.fill();
    k.fillStyle=INK;k.beginPath();k.arc(x*s+lx*r*.45,y+ly*r*.45,r*(wide?.36:.52),0,TAU);k.fill()}
  k.strokeStyle=INK;k.lineWidth=s*.06;k.lineCap='round';k.beginPath();
  if(wide){k.ellipse(0,s*.2,s*.07,s*.09,0,0,TAU);k.fill()}else{k.arc(0,s*.11,s*.14,.25,PI-.6);k.stroke()}
}
const lasts=(last,r0,top)=>{const a=clamp(last*.6,1,58);return a/(r0*Math.log(top/r0))*(1-r0/top)+(last-a)/top};
function bolt(s){   // jagged, redrawn every frame so it flickers
  const n=Math.max(3,Math.hypot(s.x1-s.x0,s.y1-s.y0)/26|0),pts=[];for(let i=0;i<=n;i++){const e=i&&i<n?rand(-13,13):0;pts.push([lerp(s.x0,s.x1,i/n)+e,lerp(s.y0,s.y1,i/n)+e*.7])}
  g.lineJoin=g.lineCap='round';for(const[c,w]of[[INK,18],[s.c||SUN,11],['#fff',4.500]]){g.strokeStyle=c;g.lineWidth=w*(1-s.t*3);g.beginPath();pts.forEach(q=>g.lineTo(q[0],q[1]));g.stroke()}
}
function starPath(k,x,y,r,n,a,d=.56){k.beginPath();for(let i=0;i<n*2;i++){const q=i%2?r*d:r*(i%4?.86:1),b=a+i*PI/n;k.lineTo(x+Math.cos(b)*q,y+Math.sin(b)*q)}k.closePath()}
function big(txt,x,y,s,rot,fill){
  g.save();g.translate(x,y);g.rotate(rot);g.font=`400 ${s}px "Bowlby One",Impact,"Arial Black",sans-serif`;g.textAlign='center';g.textBaseline='alphabetic';g.lineJoin='round';
  g.strokeStyle=INK;g.lineWidth=s*.16;g.strokeText(txt,0,s*.44);g.strokeText(txt,0,s*.36);g.fillStyle=fill;g.fillText(txt,0,s*.36);g.restore();
}
function tileset(S,d){   // every tile is drawn once at its size, the first time it is needed
  const ink=v=>skin.arrow?skin.arrow[v>4?4:v-1]:skin.ink,q=Math.ceil(S*1.4*d),have={},how={shell,ice,plate,g10:rocket,g11:rocket,g12:magnet,g13:(k,s)=>corners(k,s,ink(8)),g14:parrot,storm:(k,s)=>icon(k,'zap',s*.66),g5:(k,s)=>glyph(k,s,true,false,ink(5)),g6:(k,s)=>glyph(k,s,true,false,ink(5)),g8:(k,s)=>glyph(k,s,true,true,ink(8))};
  for(let v=1;v<15;v++){how[v]=v===7?bomb:(k,s)=>block(k,s,v);if(v<5)how['g'+v]=(k,s)=>glyph(k,s,false,false,ink(v));how['c'+v]=k=>{const z=Math.max(7,S*.25);k.fillStyle=INK;k.fillRect(-z/2-1.5,-z/2-1.5,z+3,z+3);k.fillStyle=BIT[v][0];k.fillRect(-z/2,-z/2,z,z)}}
  return{S,d,w:q/d,of(n){let c=have[n];if(!c){c=have[n]=document.createElement('canvas');c.width=c.height=q;const k=c.getContext('2d');k.scale(d,d);k.translate(q/d/2,q/d/2);if(how[n])how[n](k,S);else odd(k,S,+n.slice(-1),n.slice(0,-1),ink(+n.slice(-1)))}return c}};   // a name like hop2: an arrow with something on it, and its way
}
class Board{
  // place(columns, rows) says how big a tile is and where the board stands. per: cubes a tile leaves behind. caught(cube): it has come to rest
  constructor(o){Object.assign(this,{S:40,bx:0,by:0,d:1,mode:'off',tiles:[],grid:[],hover:null,glow:-1,heat:0,heatTo:0,zoom:1,zoomTo:1,fx:0,fy:0,shake:0,jolt:13,flash:0,ts:1,slow:false,freeze:0,punch:1,punchV:0,front:0,frontV:0,won:0,pops:0,tau:0,clock:0,quiet:false,R:null,per:3,pace:[8,30],least:0,hold:1.7,cubes:[],bits:[],stars:[],rings:[],bolts:[]},o)}
  play(...a){if(!this.quiet)play(...a)}
  popped(){}   // one more tile has gone
  X(t){return this.bx+(t.x+.5)*this.S+t.ox}
  Y(t){return this.by+(t.y+.5)*this.S+t.oy}
  load(lv){
    const W=this.W=lv.rows[0].length,H=this.H=lv.rows.length;Object.assign(this,{lv,tiles:[],grid:Array(W*H).fill(null),mode:'play',R:null,pops:0,heatTo:0,slow:false,zoomTo:1,front:0,hover:null});
    lv.rows.forEach((r,y)=>[...r].forEach((ch,x)=>{const v=CODE.indexOf(ch),c=y*W+x;if(v<1)return;const has=k=>!!lv[k]&&lv[k].includes(c),group=f=>(lv.lock||[]).findIndex(f),t={x,y,c,v,odd:ODD.find(has)||'',guard:((lv.shield||[]).find(q=>q[0]===c)||[0,0])[1],key:group(q=>q[0]===c),pad:group(q=>q.indexOf(c)>0),lock:group(q=>q.indexOf(c)>0)>=0,late:!calm&&has('dial')?.7:0,spin:0,turn:0,twin:(lv.twin||[]).findIndex(q=>q.includes(c)),ghost:!!lv.ghost&&lv.ghost.includes(c),shell:!!lv.tough&&lv.tough.includes(c),ice:((lv.ice||[]).find(q=>q[0]===c)||[0,0])[1],on:true,ox:0,oy:0,vx:0,vy:0,s:calm?1:0,sv:0,wait:calm?0:.05+(x+y)*.022,eyes:0};this.tiles.push(t);this.grid[c]=t}));
    this.N=this.tiles.length;if(this.lv&&this.d)this.fit(this.d);
  }
  fit(d){this.d=d;if(!this.lv)return;[this.S,this.bx,this.by]=this.place(this.W,this.H);if(!this.spr||this.spr.S!==this.S||this.spr.d!==d)this.spr=tileset(this.S,d);this.cubes=[]}
  at(x,y){let b=null,d=(this.S*1.6)**2;for(const t of this.tiles)if(t.on&&t.v!==14){const e=(this.X(t)-x)**2+(this.Y(t)-y)**2;if(e<d){d=e;b=t}}return b}
  get lazy(){return this.mode==='play'&&!this.cubes.length&&!this.hover&&this.ready}
  get ready(){return this.mode==='play'&&!this.tiles.some(t=>t.on&&(t.wait>0||t.late>0))}
  tap(t,kind){   // kind: 'bomb' or 'zap', which come from outside. A bomb can land in a gap, too
    if(!this.ready||!t||!(t.on||kind==='bomb'))return false;if(kind!=='bomb'){if(t.ice){t.sv+=5;this.play('tick',.6,1.7);this.play('coin',.16,1.5);return false}if(t.lock||(t.v===14&&!kind&&!this.quiet)){t.sv+=5;this.play('latch',.5,.8);return false}}   // frozen and locked tiles can't be set off by hand, and on the website a parrot isn't either
    const a=new Uint8Array(this.W*this.H),b=Array(this.W*this.H).fill(0);for(const q of this.tiles)if(q.on){a[q.c]=q.ice?ICE+q.ice:q.lock?LOCK:q.shell?SHELL:1;b[q.c]=q.v}
    const R=this.R={ev:[],segs:[],zaps:[],cracks:[],tinks:[],thaws:[],pairs:[],end:0,kind,spot:t},end=l=>l.length?l[l.length-1].t:0;R.pops=chain(this.W,this.H,b,a,t.c,kind,R,this.lv);R.board=kind?chain.board:wind(chain.board,a,this.lv);
    R.last=Math.max(end(R.ev),end(R.cracks));R.end=Math.max(R.end,R.last);R.clear=this.pops+R.pops===this.N;R.turns=R.segs.filter(s=>s.on).sort((p,q)=>p.t1-q.t1);[R.r0,R.top]=this.pace;while(R.top>R.r0*1.1&&lasts(R.last,R.r0,R.top)<this.least)R.top*=.94;
    {const e=R.ev.filter(e=>e.t<R.last);R.held=e.length?Math.max(end(e),R.last-1.2):0}
    this.mode='fuse';this.fuse=kind==='bomb'?.42:kind?.24:.17;this.tau=0;this.next={ev:0,zaps:0,cracks:0,tinks:0,pairs:0,turns:0,opens:0,paints:0,clangs:0,echoes:0,lobs:0};this.hover=null;this.glow=-1;if(!kind)t.sv-=7;this.play('ratchet',.6,.8);return true;
  }
  land(t,kind){   // a powerup hits
    const S=this.S,x=this.X(t),y=this.Y(t);if(kind==='zap'){this.bolts.push({x0:x+rand(-90,90),y0:-20,x1:x,y1:y,t:0});return this.play('zap',.9)}
    for(const k of this.tiles)if(k.on&&Math.abs(k.x-t.x)<2&&Math.abs(k.y-t.y)<2){if(k.ice){k.ice=0;this.thaw(k)}else if(k.shell)this.crack(k);k.lock=false}
    this.rings.push({x,y,t:0,r:S*3});this.stars.push({x,y,t:0,d:.24,r:S*2.1,a:rand(0,6),c:SUN});this.shake=calm?0:Math.min(1,this.shake+.6);this.play('thump',1,.7);
  }
  turn(t,v){const a=ANG[v]-ANG[t.v];t.turn=Math.atan2(Math.sin(a),Math.cos(a));t.v=v;t.spin=calm?0:1;t.sv+=6}
  step(dt){
    this.clock+=dt;if(this.freeze>0){this.freeze-=dt;dt*=.03}this.ts+=((this.slow?.14:1)-this.ts)*Math.min(1,dt*(this.slow?26:14));const w=dt*this.ts,R=this.R;
    if(this.mode==='fuse'&&(this.fuse-=dt)<=0){this.mode='run';if(R.kind)this.land(R.spot,R.kind)}
    if(this.mode==='run'){
      let rate=R.r0*(R.top/R.r0)**clamp(this.tau/clamp(R.last*.6,1,58),0,1);const u=this.next;
      if(R.clear&&this.tau>=R.held&&u.ev&&!calm){   // the last one sees it coming
        if(!this.slow){this.slow=true;const t=this.grid[R.ev[R.ev.length-1].c];this.fx=this.X(t);this.fy=this.Y(t);this.zoomTo=this.zooms?clamp(88/this.S,1.2,1.7):1;for(const e of R.ev)if(e.t===R.last)this.grid[e.c].eyes=2;this.play('swell',.9,1.225/(R.last-this.tau))}rate=1.75}
      this.tau=R.clear&&!calm&&this.tau<R.held?Math.min(R.held,this.tau+rate*dt):this.tau+rate*dt;const due=k=>u[k]<R[k].length&&(R[k][u[k]].t??R[k][u[k]].t1)<=this.tau?R[k][u[k]++]:null;let e;
      while(e=due('zaps')){const p=this.grid[e.a],q=this.grid[e.b];this.bolts.push({x0:this.X(p),y0:this.Y(p),x1:this.X(q),y1:this.Y(q),t:0});this.play('zap',.36,rand(1,1.5))}
      while(e=due('cracks'))this.crack(this.grid[e.c]);while(e=due('tinks')){const t=this.grid[e.c];if(t.ice){t.sv+=4;this.play('tick',.45,1.8)}}
      while(e=due('pairs')){const p=this.grid[e.a],q=this.grid[e.b];this.bolts.push({x0:this.X(p),y0:this.Y(p),x1:this.X(q),y1:this.Y(q),t:0,c:PAIRS[p.twin%PAIRS.length]});q.sv+=9;this.play('pluck',.34,2,0,.3);this.play('pluck',.34,3,.05,.3)}
      while(due('turns')){this.play('coin',.2,rand(.7,1.1));if(this.lv.gate)this.play('drop',.22,rand(1.3,1.7))}
      while(e=due('ev'))this.pop(this.grid[e.c]);
      while(e=due('opens')){const t=this.grid[e.c];if(t.on&&t.lock){t.lock=false;t.sv+=9;this.shards(t,[KEYS[t.pad%8],'#dfe6fb'],calm?2:5);this.play('latch',.5,rand(.95,1.08));this.rings.push({x:this.X(t),y:this.Y(t),t:0,r:this.S*1.2})}}
      while(e=due('paints')){const t=this.grid[e.c];for(const c of e.to){const k=this.grid[c];if(k.on)this.turn(k,e.v)}this.stars.push({x:this.X(t),y:this.Y(t),t:0,d:.26,r:this.S*1.7,a:rand(0,6),c:PAPER});this.play('splat',.7,rand(.9,1.1))}
      while(e=due('clangs')){const t=this.grid[e.c];if(!calm){t.vx+=DX[e.d]*this.S*3;t.vy+=DY[e.d]*this.S*3}this.rings.push({x:this.X(t)-DX[e.d]*this.S*.5,y:this.Y(t)-DY[e.d]*this.S*.5,t:.12,r:this.S*.8});this.play('clang',.32,rand(.94,1.1))}
      while(e=due('echoes')){const t=this.grid[e.c];this.rings.push({x:this.X(t),y:this.Y(t),t:0,r:this.S*1.4});this.play('pluck',.24,1.5,0,.6)}
      while(e=due('lobs'))if(!e.out){const x=this.bx+(e.x+.5)*this.S,y=this.by+(e.y+.5)*this.S;this.rings.push({x,y,t:0,r:this.S*2.2});this.stars.push({x,y,t:0,d:.2,r:this.S*1.5,a:rand(0,6),c:SUN});this.play('thump',.8,.8)}
      if(u.ev===R.ev.length&&u.cracks===R.cracks.length){if(R.clear)this.win();else if(this.tau>R.end+.3){this.mode='play';for(const t of this.tiles)if(t.on&&t.v!==R.board[t.c])this.turn(t,R.board[t.c])}}
    }else if(R&&this.mode!=='fuse'&&this.mode!=='back'&&this.tau<R.end+3)this.tau+=dt*16;
    if(this.mode==='won'){this.won+=dt;if(this.won>.5)this.heatTo=0;this.frontV+=((1-this.front)*300-this.frontV*17)*w;this.front+=this.frontV*w;if(this.won>this.hold){this.mode='off';this.done()}}
    this.heat+=(this.heatTo-this.heat)*Math.min(1,dt*(this.mode==='won'?3:9));this.shake=Math.max(0,this.shake-w*(this.mode==='won'?1.5:2.6));this.flash=Math.max(0,this.flash-dt*3.6);this.zoom+=((calm?1:this.zoomTo)-this.zoom)*Math.min(1,dt*(this.slow?7:9));this.punchV+=((1-this.punch)*420-this.punchV*20)*w;this.punch+=this.punchV*w;
    for(const t of this.tiles){if(!t.on)continue;if(t.wait>0){if((t.wait-=dt)<=0&&this.tick)this.tick();continue}if(t.late>0&&(t.late-=dt)<=0){t.late=0;t.spin=1;t.turn=PI/2;t.sv+=5;this.play('ratchet',.4,1.1)}if(t.spin)t.spin=Math.max(0,t.spin-dt*5);t.sv+=(((t===this.hover?1.1:1)-t.s)*560-t.sv*23)*w;t.s+=t.sv*w;t.vx+=(-t.ox*520-t.vx*20)*w;t.vy+=(-t.oy*520-t.vy*20)*w;t.ox+=t.vx*w;t.oy+=t.vy*w}
    for(const q of this.cubes){q.t+=w;q.vx*=1-1.1*w;q.vy+=1300*w;q.x+=q.vx*w;q.y+=q.vy*w;q.r+=q.vr*w}this.cubes=this.cubes.filter(q=>!this.caught(q));
    for(const q of this.bits){q.t+=w;q.vy+=1100*w;q.x+=q.vx*w;q.y+=q.vy*w;q.r+=q.vr*w}this.bits=this.bits.filter(q=>q.t<.75);
    for(const[l,n]of[['stars',0],['rings',.4],['bolts',.16]]){for(const s of this[l])s.t+=dt;this[l]=this[l].filter(s=>s.t<(n||s.d))}
  }
  shards(t,c,n){const x=this.X(t),y=this.Y(t),k=Math.max(.7,this.S/46);for(let i=0;i<n;i++){const a=rand(0,TAU),v=rand(120,430)*k;this.bits.push({x,y,vx:Math.cos(a)*v,vy:Math.sin(a)*v-130,r:rand(0,6),vr:rand(-14,14),t:0,z:this.S*rand(.1,.22),c:pick(c)})}}
  crack(t){t.shell=false;t.sv-=9;this.shards(t,['#bdb5da','#8e84b4'],calm?3:8);this.play('crack',.75,rand(.92,1.08));this.rings.push({x:this.X(t),y:this.Y(t),t:0,r:this.S*1.1})}
  thaw(t){t.sv+=11;this.shards(t,['#d3f3ff','#8fd3f5','#ffffff'],calm?4:12);this.play('shatter',.8,rand(.95,1.08));this.play('pluck',.4,2,0,.5);this.rings.push({x:this.X(t),y:this.Y(t),t:0,r:this.S*1.9})}
  pop(t){
    t.shell=false;t.ice=0;t.lock=false;for(const k of this.tiles)if(k.on&&k.ice&&k!==t){if(--k.ice)k.sv+=1.6;else this.thaw(k)}
    t.on=false;this.pops++;this.popped();const S=this.S,x=this.X(t),y=this.Y(t),large=t.v===7||(t.v>8&&t.v<13),last=this.R.clear&&this.pops===this.N,h=this.heatTo=this.pops/this.N,k=S/46;
    if(!calm){this.punchV+=2.6;this.shake=Math.min(1,this.shake+.05+.07*h+(large?.32:0))}
    this.stars.push({x,y,t:0,d:.17,r:S*(large?1.7:.92),a:rand(0,6),c:BIT[t.v][0]});if(large||last)this.rings.push({x,y,t:0,r:S*(last?9:2.4)});
    for(let i=0;i<(calm?1:this.per);i++){const a=rand(0,TAU),v=rand(80,400)*Math.max(.8,k);this.cubes.push({x,y,vx:Math.cos(a)*v,vy:Math.sin(a)*v-150,r:rand(0,6),vr:rand(-13,13),t:0,v:t.v})}
    const f=S*(large?46:15);if(!calm)for(const q of this.tiles){if(!q.on)continue;const dx=q.x-t.x,dy=q.y-t.y,d=dx*dx+dy*dy;if(d<7){const m=f/d/Math.sqrt(d);q.vx+=dx*m;q.vy+=dy*m}}
    if(last||this.quiet)return;if(t.v===9)this.play('zap',.7,.8);if(t.v===10||t.v===11)this.play('whiff',1,.6);if(t.odd==='lob')this.play('whiff',.8,1.1);
    const now=ac?ac.currentTime:0,n=this.N;if(now-noteAt>(n>40?.032:.02)){noteAt=now;note(this.pops-1,.42+.12*h,n);this.play('pop',.42+.2*h,rand(.95,1.05)*(1+.35*h));this.play('thump',large?.8:.2+.12*h,large?.85:1.5)}else if(large)this.play('thump',.8,.85);
  }
  win(){this.mode='won';this.won=0;this.slow=false;this.ts=1;this.freeze=calm?0:.09;this.flash=calm?0:.95;this.shake=calm?0:1;this.zoomTo=1;this.front=calm?1:1.9;this.frontV=0;this.play('boom',1);this.play('thump',.9,.8);[0,4,7,12,16,19,24].forEach((s,i)=>this.play('pluck',.4,2**(s/12)*.5,.05+i*.022,.5));if(this.gone)this.gone(this.N)}
  // The way a shot from this tile would go, drawn as dots to whatever it would hit.
  aim(t){
    const S=this.S,at=(x,y)=>[this.bx+(x+.5)*S,this.by+(y+.5)*S],L=laid(this.lv,this.W*this.H);if(t.v===7||t.ice||t.lock)return;const box=(k,w=.045)=>{g.lineWidth=S*w;rr(g,this.X(k)-S*.47,this.Y(k)-S*.47,S*.94,S*.94,S*.22);g.stroke()};
    if(t.key>=0){g.strokeStyle=KEYS[t.key%8];for(const k of this.tiles)if(k.on&&k.lock&&k.pad===t.key)box(k,.07)}if(t.odd==='lob'){g.strokeStyle=PAPER;const x=t.x+3*DX[t.v-1],y=t.y+3*DY[t.v-1];for(const k of this.tiles)if(k.on&&k!==t&&Math.abs(k.x-x)<2&&Math.abs(k.y-y)<2)box(k);return}
    g.strokeStyle=PAPER;g.lineCap='round';for(const d0 of FIRES[t.v]){let d=d0,x=t.x,y=t.y,n=0,jump=t.odd==='hop';g.lineWidth=S*.09;g.setLineDash([S*.02,S*.2]);g.lineDashOffset=calm?0:-this.clock*S*1.4;g.beginPath();g.moveTo(...at(x+DX[d]*.5,y+DY[d]*.5));let hit=null;
      while(n++<40){x+=DX[d];y+=DY[d];if(x<0||y<0||x>=this.W||y>=this.H){g.lineTo(...at(x-DX[d]*.2,y-DY[d]*.2));if(!L.wrap)break;x=(x+this.W)%this.W;y=(y+this.H)%this.H;g.moveTo(...at(x-DX[d]*.8,y-DY[d]*.8))}const c=y*this.W+x,k=this.grid[c];if(k&&k.on){if(jump){jump=false;continue}if(k.guard&&t.v<10&&(k.guard&sides(d))===sides(d)){g.lineTo(...at(x-DX[d]*.6,y-DY[d]*.6));break}hit=k;g.lineTo(...at(x-DX[d]*.5,y-DY[d]*.5));if(!k.ghost&&t.v<10)break;continue}if(L.gate&&L.gate[c]>=0){g.lineTo(...at(x,y));x=L.gate[c]%this.W;y=L.gate[c]/this.W|0;g.moveTo(...at(x,y))}else if(L.glass&&L.glass[c]){g.lineTo(...at(x,y));d=BOUNCE[L.glass[c]][d]}else if(L.fan&&L.fan[c]){g.lineTo(...at(x,y));d=L.fan[c]-1}else if(t.v<10||t.v>11)for(let e=0;e<4;e++){const m=e!==d&&x+DX[e]>=0&&x+DX[e]<this.W&&this.grid[c+DX[e]+DY[e]*this.W];if(m&&m.on&&m.v===12&&!m.ice&&!m.lock){g.lineTo(...at(x,y));d=e;break}}}
      g.stroke();g.setLineDash([]);if(hit){g.lineWidth=S*.045;rr(g,this.X(hit)-S*.47,this.Y(hit)-S*.47,S*.94,S*.94,S*.22);g.stroke()}}
  }
  tile(t){
    const S=this.S,x=this.X(t),y=this.Y(t),o=this.spr.w,P=n=>this.spr.of(n);let s=t.s;if(s<=.01)return;
    if(t.c===this.glow&&this.mode==='play'){const p=calm?0:(this.clock*1.3)%1,q=calm?0:Math.sin(this.clock*8);s*=1.22+.12*q;g.fillStyle=SUN;g.strokeStyle=INK;g.lineWidth=S*.09;starPath(g,x,y,S*(1.25+.12*q),11,calm?0:this.clock*.9,.68);g.fill();g.stroke();if(!calm){g.strokeStyle=PAPER;g.globalAlpha=1-p;g.lineWidth=S*.12;g.beginPath();g.arc(x,y,S*(1+p*1.9),0,TAU);g.stroke();g.globalAlpha=1}}
    g.save();g.translate(x,y);g.scale(s,s);if(t.late>0)g.rotate(-PI/2);else if(t.spin)g.rotate(-t.spin*t.spin*t.turn);if(t.ghost)g.globalAlpha=.8+(calm?0:.08*Math.sin(this.clock*3+t.c));g.drawImage(P(t.v),-o/2,-o/2,o,o);
    if(t.eyes){const l=t.eyes===1?[calm?0:Math.sin(this.clock*5+t.c),.2]:this.gaze(t);eyes(g,S,l[0],l[1],t.eyes>1)}   // 1: it got away. 2: it sees something coming
    else if(t.v===9){const f=calm?0:Math.sin(this.clock*13+t.c*2)*Math.sin(this.clock*3.1+t.c),z=o*(1+.09*f);g.translate(0,-S*.05);g.rotate(f*.13);g.drawImage(P('storm'),-z/2,-z/2,z,z)}
    else if(t.odd&&t.v<5)g.drawImage(P(t.odd+t.v),-o/2,-o/2,o,o);
    else if(t.v!==7){g.translate(0,-S*.055);g.rotate(ANG[t.v]);g.drawImage(P('g'+t.v),-o/2,-o/2,o,o)}
    else{const a=calm?0:this.clock*20+t.c;g.fillStyle=PAPER;starPath(g,S*.36,-S*.39,S*(.13+.05*Math.sin(a)),5,a*.3,.45);g.fill()}
    g.restore();
    if(t.ghost){g.strokeStyle=PAPER;g.lineWidth=S*.045;g.setLineDash([S*.1,S*.09]);g.lineDashOffset=calm?0:-this.clock*S*.25;rr(g,x-S*.47*s,y-S*.49*s,S*.94*s,S*.98*s,S*.22);g.stroke();g.setLineDash([])}
    if(t.twin>=0){const q=PAIRS[t.twin%PAIRS.length];for(const[w,c]of[[.17,INK],[.1,q]]){g.strokeStyle=c;g.lineWidth=S*w*s;rr(g,x-S*.42*s,y-S*.445*s,S*.84*s,S*.87*s,S*.17);g.stroke()}const a=x-S*.32*s,b=y-S*.34*s,r=S*.17*s,dot=(x,y,r,c)=>{g.fillStyle=c;g.beginPath();g.arc(x,y,r,0,TAU);g.fill()};dot(a,b,r+S*.04,INK);dot(a,b,r,q);dot(a-S*.055,b,S*.028,INK);dot(a+S*.055,b,S*.028,INK)}
    if(t.shell||t.ice){g.save();g.translate(x,y);g.scale(s,s);g.drawImage(P(t.ice?'ice':'shell'),-o/2,-o/2,o,o);g.restore();if(t.ice&&s>.4)big(String(t.ice),x,y-S*.03,S*(t.ice>9?.44:.56)*s,0,PAPER)}
    if(t.guard)for(let i=0;i<4;i++)if(t.guard&1<<i){g.save();g.translate(x,y);g.scale(s,s);g.rotate(i*PI/2);g.drawImage(P('plate'),-o/2,-o/2,o,o);g.restore()}
    if(t.lock){const c=KEYS[t.pad%8];g.fillStyle='rgba(23,11,59,.42)';rr(g,x-S*.4*s,y-S*.45*s,S*.8*s,S*.8*s,S*.15);g.fill();for(const[w,q]of[[.16,INK],[.09,c]]){g.strokeStyle=q;g.lineWidth=S*w*s;rr(g,x-S*.42*s,y-S*.445*s,S*.84*s,S*.87*s,S*.17);g.stroke()}g.save();g.translate(x+S*.24*s,y+S*.2*s);padlock(g,S*.46*s,c);g.restore()}
    if(t.key>=0){g.save();g.translate(x-S*.29*s,y-S*.32*s);keyhead(g,S*.42*s,KEYS[t.key%8]);g.restore()}
  }
  gaze(t){for(const s of this.R?this.R.segs:[])if(this.tau>=s.t0&&this.tau<s.t1&&!s.out){const m=s.t1-s.t0;if(s.x+DX[s.d]*m===t.x&&s.y+DY[s.d]*m===t.y){const k=this.tau-s.t0,dx=s.x+DX[s.d]*k-t.x,dy=s.y+DY[s.d]*k-t.y,d=Math.hypot(dx,dy)||1;return[dx/d,dy/d]}}return[0,0]}
  fixtures(){
    const S=this.S,W=this.W,at=c=>[this.bx+(c%W+.5)*S,this.by+((c/W|0)+.5)*S];
    if(this.lv.wrap)rims(g,this.bx-7,this.by-7,this.bx+S*W+7,this.by+S*this.H+7,calm?0:-this.clock*14);for(const[c,d]of this.lv.fan||[]){const[x,y]=at(c);g.save();g.translate(x,y);fan(g,S,d,calm?.3:this.clock*7);g.restore()}
    for(const[i,p]of(this.lv.gate||[]).entries())for(const c of p){const[x,y]=at(c),a=calm?.4:this.clock*2.4;g.fillStyle=INK;g.beginPath();g.arc(x,y,S*.44,0,TAU);g.fill();g.strokeStyle=PAIRS[i];g.lineWidth=S*.1;g.beginPath();g.arc(x,y,S*.36,0,TAU);g.stroke();g.lineCap='round';g.lineWidth=S*.065;for(let k=0;k<3;k++){g.beginPath();g.arc(x,y,S*(.09+k*.075),a*(1+k*.2)+k*2,a*(1+k*.2)+k*2+3.6);g.stroke()}}
    for(const[c,s]of this.lv.mirror||[]){const[x,y]=at(c);g.save();g.translate(x,y);g.rotate(s?PI/4:-PI/4);for(const[w,h,q]of[[1.06,.27,INK],[.97,.18,'#39c8ff'],[.97,.09,'#d9f4ff']]){g.fillStyle=q;rr(g,-S*w/2,-S*(h/2)-(q==='#d9f4ff'?S*.035:0),S*w,S*h,S*h/2);g.fill()}g.restore()}
  }
  draw(gc){   // gc: the colour behind it, for the big pale number
    const{S,bx,by,W,H,R}=this,cx=bx+S*W/2,cy=by+S*H/2,q=this.shake*this.shake*this.jolt;g.save();if(!this.lv)return g.restore();
    const kx=lerp(this.fx,cx,clamp((this.zoom-1)*1.1,0,1)),ky=lerp(this.fy,cy,clamp((this.zoom-1)*1.1,0,1));g.translate(kx+rand(-q,q),ky+rand(-q,q));g.rotate(rand(-q,q)*.0016);g.scale(this.zoom,this.zoom);g.translate(-this.fx,-this.fy);
    if(gc&&this.pops&&this.mode!=='won'&&this.mode!=='off'){const s='×'+this.pops,z=Math.min(S*H*.72,S*W*1.25/s.length)*this.punch;g.fillStyle=css(mix(gc,WHITE,.3+.25*this.heat));g.font=`400 ${z}px "Bowlby One",Impact,sans-serif`;g.textAlign='center';g.textBaseline='alphabetic';g.fillText(s,cx,cy+z*.36)}
    if(this.lv.gate||this.lv.mirror||this.lv.fan||this.lv.wrap)this.fixtures();const top=[];for(const t of this.tiles)if(t.on){if(t.eyes||t===this.hover||t.c===this.glow)top.push(t);else this.tile(t)}
    if(this.hover&&this.hover.on&&this.mode==='play')this.aim(this.hover);for(const t of top)this.tile(t);
    if(R&&this.mode!=='won'&&this.mode!=='off'){const tips=[];g.lineCap='round';
      for(const[wd,c]of[[.25,INK],[.14,PAPER]]){g.strokeStyle=c;g.lineWidth=S*wd;g.beginPath();for(const s of R.segs){const k=this.tau-s.t0,m=s.t1-s.t0;if(k<=0||k>=m+(s.out?3:0))continue;const h=s.out||s.on?k:k*(m-.5)/m,j=Math.max(Math.min(.3,h),h-1),x=bx+(s.x+.5)*S,y=by+(s.y+.5)*S,up=k=>{let z=0;if(s.hop)for(const q of s.hop)z=Math.max(z,1-(k+s.t0-q)**2);return z*S*.8};g.moveTo(x+DX[s.d]*j*S,y+DY[s.d]*j*S-up(j));g.lineTo(x+DX[s.d]*h*S,y+DY[s.d]*h*S-up(h));if(wd===.25)tips.push(x+DX[s.d]*h*S,y+DY[s.d]*h*S-up(h))}g.stroke()}
      g.fillStyle=SUN;g.strokeStyle=INK;g.lineWidth=S*.05;for(let i=0;i<tips.length;i+=2){starPath(g,tips[i],tips[i+1],S*(.27+.05*Math.sin(this.clock*40+i)),6,this.clock*9,.5);g.fill();g.stroke()}
      for(const q of R.lobs){const u=(this.tau-q.t0)/(q.t1-q.t0);if(u<=0||u>=(q.out?1.4:1))continue;const x=q.c%W+DX[q.d]*3*u,y=(q.c/W|0)+DY[q.d]*3*u,z=Math.sin(Math.min(1,u)*PI);g.save();g.translate(bx+(x+.5)*S,by+(y+.5)*S-z*S*1.25);g.rotate(u*6);bomb(g,S*(.85+.35*z));g.restore()}}
    puffs(this);for(const s of this.bolts)bolt(s);for(const q of this.bits){const z=q.z*(1-q.t/.75)+1;g.save();g.translate(q.x,q.y);g.rotate(q.r);g.fillStyle=INK;g.fillRect(-z/2-1.5,-z/2-1.5,z+3,z+3);g.fillStyle=q.c;g.fillRect(-z/2,-z/2,z,z);g.restore()}g.restore();
    const o=this.spr.w;for(const q of this.cubes){g.save();g.translate(q.x,q.y);g.rotate(q.r);g.drawImage(this.spr.of('c'+q.v),-o/2,-o/2,o,o);g.restore()}
    if(this.mode==='won')this.score(cx,cy,Math.min(this.most||190,S*W*1.35/(1+String(this.N).length),S*H*.6),'×'+this.N,this.front)
  }
  score(x,y,z,s,f){const b=calm?0:Math.sin(this.clock*2.4)*.02;slam(x,y,z*f,s,-.07+b,this.wide||1e4,calm?0:this.clock*.12)}
}
function slam(x,y,z,s,turn,most=1e4,spin=0){g.fillStyle='#ff5330';g.strokeStyle=INK;g.lineWidth=z*.07;g.lineJoin='miter';starPath(g,x,y,Math.min(most,z*(.6+s.length*.33)),17,spin,.8);g.fill();g.stroke();big(s,x,y,z,turn,PAPER)}
function puffs(o){   // the rings and paper bursts of everything that popped just now
  for(const s of o.rings){const u=s.t/.4;g.strokeStyle=PAPER;g.globalAlpha=1-u;g.lineWidth=(s.w||o.S*.34)*(1-u);g.beginPath();g.arc(s.x,s.y,s.r*(1-(1-u)**3),0,TAU);g.stroke();g.globalAlpha=1}
  for(const s of o.stars){const u=s.t/s.d,r=s.r*(.55+.45*(1-(1-u)**3));g.fillStyle=INK;starPath(g,s.x,s.y,r*1.16,9,s.a);g.fill();g.fillStyle=PAPER;starPath(g,s.x,s.y,r,9,s.a);g.fill();if(u<.6){g.fillStyle=s.c;starPath(g,s.x,s.y,r*.55,9,s.a);g.fill()}}
}
function glove(k,x,y,a){k.save();k.translate(x,y);k.rotate(a);k.fillStyle=INK;const blob=(g)=>{k.beginPath();k.arc(0,0,12+g,0,TAU);k.fill();for(const[q,z]of[[-.66,15],[0,18],[.66,15]]){k.beginPath();k.arc(Math.sin(q)*z,-Math.cos(q)*z,5.200+g,0,TAU);k.fill()}k.beginPath();k.arc(14.500,3,5+g,0,TAU);k.fill()};blob(4.500);k.fillStyle=PAPER;blob(0);k.restore()}
// Made by site/boards.mjs. Whichever tile is tapped, the whole board goes. glow and start are the tiles that go off by themselves.
const BOARDS=[
 {"name":"face","glow":83,"rows":["..>>v>vv<v<..",".++<|^v+^+^+.","+<<+<+>>>>^+v","v<...^<+...v<","v+*..>^+*..>v",">v...^<<...v+","v+>>>>>^><+<v","|v.........v^","++.........^+","^>+.......>+^",".^<v<...v<v<.","..^-^-<<<^<.."]},
 {"name":"heart","glow":71,"rows":[".>>v...*>*.","+^<>v.+^v<+","|>+|<>^v*v|",">^v>v+->v^+","^<*v+v^<>+^",".^<>v^v^++.","..^<+v^>+..","...+<+>^...","....^+^....",".....^....."]},
 {"name":"bomb","glow":81,"rows":[".......+-+.","......>+.*.",".....>v....","...>*^>v...","..>^v^<>v..",".>^+<>^v+v.","|+<>+^<^v>v","+++<v>^|^+<",".^>*v|<^v<.","..^<>>^+<..","...*<<*<..."]}]
;const TRICKS=[
 {"rows":["v.<.<","v>*<^",">^><^"],"start":12},
 {"rows":[">.@.<",">>.>^",".>>^.",">...^"],"start":5},
 {"rows":["v><<<",">.v.^",">^+<^"],"tough":[2,7,12],"start":10},
 {"rows":[".v>v.","++<>v","+.<.<"],"ice":[[2,5],[7,8]],"start":1},
 {"rows":[">v...<","^....^","....v<",">+..<^"],"gate":[[2,10],[13,17]],"start":0},
 {"rows":[".<>>.",".^...",".^.<.","...^.",".>^^."],"mirror":[[0,0],[4,1],[20,1],[24,0]],"start":1},
 {"rows":["v^..<v",".^..<.",">>..^^"],"twin":[[1,4],[12,17]],"start":13},
 {"rows":[".v.<.","vv=^v","..!..",">>^^<"],"start":9},
 {"rows":["..v..","vv+<<","..^..",">>.>^"],"ghost":[6,7,8],"start":6},
 {"rows":[">...<","..M..","+.-.+",".^M^."],"start":0},
 {"rows":[">v<<<",".>.v.",">+<+^"],"hop":[2,12],"start":14},
 {"rows":["v-.-v","v^<+v",">+.^<"],"shield":[[1,2],[13,8]],"start":0},
 {"rows":[">>.<<","^v-v^","^<.>^"],"fan":[[2,2],[12,0]],"start":6},
 {"rows":["v.<.<",">X<X<",">.^.^"],"start":4},
 {"rows":["v<>.<",">.+.v","^.^<<"],"lock":[[2,4,9,14]],"start":2},
 {"rows":[">>.<v",".>>v.","^^.<<"],"echo":[1,7,13],"start":7},
 {"rows":["v.P.<","v>P<^",">.+.^"],"start":8},
 {"rows":["v..<<",">..<^",">v..<","^>..^"],"lob":[0,5,14,19],"start":15},
 {"rows":[">.>.v","+>><v","^.<.<"],"dial":[2,6,8,12],"start":7},
 {"rows":["v...<","+>><^",">.+.^"],"paint":[7],"start":6},
 {"rows":["^..<",">..^","^>.<",">..^"],"wrap":true,"start":3}]
;

/* ---------- the website ---------- above this come the game's rules, its drawing and its sounds, just as they are in the game (tools/site.mjs) */
const doc=document,root=doc.documentElement,$=id=>doc.getElementById(id),all=(e,q)=>[...e.querySelectorAll(q)];
if(!CanvasRenderingContext2D.prototype.roundRect)CanvasRenderingContext2D.prototype.roundRect=function(x,y,w,h,r){r=Math.min(r,w/2,h/2);this.moveTo(x+r,y);this.arcTo(x+w,y,x+w,y+h,r);this.arcTo(x+w,y+h,x,y+h,r);this.arcTo(x,y+h,x,y,r);this.arcTo(x,y,x+w,y,r);this.closePath()};
{const h=skin.hue.map(x=>x.split(' '));HUE=[0,h[0],h[1],h[2],h[3],h[4],h[4],COAL,h[4],h[5],h[4],h[4],h[4],h[4],h[4]];BIT=HUE;HEAT=skin.heat.split(' ').map(rgb)}
const hot=h=>{const p=clamp(h,0,1)*(HEAT.length-1),i=Math.min(HEAT.length-2,p|0);return mix(HEAT[i],HEAT[i+1],p-i)};   // the game's ground, from cool to hot
const still=matchMedia('(prefers-reduced-motion:reduce)'),fine=matchMedia('(hover:hover) and (pointer:fine)');let calm=still.matches,total=0;
if(fine.matches)$('tap').textContent='Click';
const say=t=>{$('said').textContent=t};

/* ---------- one clock for everything ---------- it only runs while something that moves is on the screen */
const acts=[];let clock=0,was=0,going=0;
let beat=0;
function loop(n){
  going=requestAnimationFrame(loop);if(n-was<11)return;const dt=Math.min(.034,Math.max(0,(n-was)/1000)||0);was=n;clock+=dt;beat++;let any=false;   // a fast screen gets no more than it needs
  for(const a of acts)if(a.seen){any=true;a.step(dt);if(beat&1||!a.lazy())a.draw()}if(!any){cancelAnimationFrame(going);going=0}   // lazy: only the scenery is moving, and half the pictures will do
}
function wake(){if(!going&&acts.some(a=>a.seen)){was=performance.now();going=requestAnimationFrame(loop)}}
const loud=()=>$('sound').classList.toggle('away',!acts.some(a=>a.seen&&a.el.localName==='section'));
const eye=new IntersectionObserver(l=>{for(const e of l)for(const a of acts)if(a.el===e.target){a.seen=e.isIntersecting;a.full=e.intersectionRatio>.7;if(a.seen&&a.stale)refit(a);if(!a.seen&&a.away)a.away()}wake();loud()},{threshold:[0,.72]});
// A picture as big as the thing it covers, as sharp as the screen, within reason.
function refit(a){const w=a.el.clientWidth,h=a.el.clientHeight,d=Math.min(2,devicePixelRatio||1,Math.sqrt(6.5e6/(w*h||1)));a.stale=false;a.w=w;a.h=h;a.d=d;a.cv.width=Math.round(w*d);a.cv.height=Math.round(h*d);a.fit();if(a.seen&&a.k){a.k.setTransform(d,0,0,d,0,0);a.draw()}}
function act(el,o){const cv=el.querySelector('.stage'),a=Object.defineProperties({el,cv,k:cv.getContext('2d'),w:0,h:0,d:1,seen:false,stale:true,fit(){},step(){},draw(){},lazy:()=>false},Object.getOwnPropertyDescriptors(o));acts.push(a);eye.observe(el);return a}
const start=a=>{a.k.setTransform(a.d,0,0,a.d,0,0);g=a.k};
const resized=new ResizeObserver(l=>{for(const e of l)for(const a of acts)if(a.el===e.target&&(a.w!==a.el.clientWidth||a.h!==a.el.clientHeight)){a.stale=true;if(a.seen)refit(a)}});
still.addEventListener('change',()=>{calm=still.matches;for(const a of acts)a.stale=true;for(const a of acts)if(a.seen)refit(a);wake()});

/* ---------- sound ---------- off until someone asks for it */
{const b=$('sound');muted=true;if(window.AudioContext||window.webkitAudioContext)b.hidden=false;
b.onclick=()=>{muted=!muted;b.setAttribute('aria-pressed',!muted);if(muted){if(ac)ac.suspend().catch(()=>{});return}if(!ac)initAudio();if(!ac){muted=true;b.hidden=true;return}bus.gain.value=.74;ac.resume().then(()=>[0,4,7,12].forEach((s,i)=>play('pluck',.4,2**(s/12),i*.06,.4))).catch(()=>{})};
doc.addEventListener('visibilitychange',()=>{if(ac&&!muted)(doc.hidden?ac.suspend():ac.resume()).catch(()=>{})})}

// Wires a button lying over a board to it. Any tap in it counts for the nearest tile, and the keyboard sets off the marked one.
function wire(hit,el,board,first){
  hit.hidden=false;const at=e=>{const r=el.getBoundingClientRect();return board.at(e.clientX-r.left,e.clientY-r.top)};
  hit.addEventListener('click',e=>{const t=e.detail?at(e):null;first(t);board.tap(t||board.grid[board.lv.glow??board.lv.start]||board.tiles.find(t=>t.on&&!t.ice))});
  hit.addEventListener('pointermove',e=>{if(e.pointerType==='mouse'){const t=board.mode==='play'?at(e):null;if(t!==board.hover){board.hover=t;if(t)play('tick',.12,1.6)}}});hit.addEventListener('pointerleave',()=>{board.hover=null});
}

/* ---------- the first screen ---------- the whole page is the board's ground, and what pops stays lying on the floor. Three boards are
   a taste; after that, their place belongs to the 1,000 and more in the game */
{
  const el=$('play'),hit=$('set-off'),theme=doc.querySelector('meta[name=theme-color]'),more=$('more'),get=doc.querySelector('.poster>.soon,.poster>.badges');let end=null,front=0,frontV=0,ray=0,at=0,idle=0,tone='',played=false,sink=0;
  const pile={u:9,tops:[],
    fit(){const c=this.c=doc.createElement('canvas');c.width=Math.max(1,a.w*a.d);c.height=170*a.d;this.k=c.getContext('2d');this.k.scale(a.d,a.d);this.tops=new Float32Array(Math.ceil(a.w/this.u)+1)},
    take(q){const n=this.tops.length;if(q.x<-20||q.x>a.w+20)return q.y>a.h;let i=clamp(q.x/this.u|0,0,n-1);const base=a.h-15;if(q.vy<0||q.y<base-this.tops[i])return false;
      for(const j of[i-1,i+1,i-2,i+2,i-3,i+3])if(j>=0&&j<n&&this.tops[j]<this.tops[i]-3)i=j;   // it tumbles into the lowest gap beside it
      const o=board.spr.w,k=this.k,z=Math.max(7,board.S*.25);k.save();k.translate((i+.5)*this.u,170-15-this.tops[i]);k.rotate(q.r);k.drawImage(board.spr.of('c'+q.v),-o/2,-o/2,o,o);k.restore();this.tops[i]=Math.min(130,this.tops[i]+z*.62);return true},
    drop(){const m=this.tops.reduce((x,y)=>x+y,0)/this.tops.length;if(m>30)sink=Math.round(m-10)},
    settle(){if(sink<=0)return;sink--;const k=this.k;k.save();k.setTransform(1,0,0,1,0,0);k.globalCompositeOperation='copy';k.drawImage(this.c,0,Math.round(a.d));k.restore();for(let i=0;i<this.tops.length;i++)this.tops[i]=Math.max(0,this.tops[i]-1)}};
  const board=new Board({popped(){total++},zooms:true,per:3,pace:[8,30],most:200,caught:q=>pile.take(q),tick(){if(Math.random()<.3)play('tick',.12,rand(.8,1.3))},
    place(W,H){const r=hit.getBoundingClientRect(),e=el.getBoundingClientRect(),S=Math.max(12,Math.floor(Math.min(r.width/W,r.height/(H+.2),68)));this.wide=Math.min(a.w*.48,Math.max(r.width,r.height)*.62);return[S,r.left-e.left+(r.width-S*W)/2,r.top-e.top+(r.height-S*H)/2]},
    gone(n){say(`All ${n} popped.`)},done(){pile.drop();if(++at===BOARDS.length)return finish();this.least=1.5+.014*BOARDS[at].rows.join('').replace(/\./g,'').length;this.load(BOARDS[at]);idle=0}});
  board.least=2.7;
  function finish(){const focused=doc.activeElement===hit;hit.hidden=true;more.append(get.cloneNode(true));get.style.visibility='hidden';more.hidden=false;if(focused)more.focus({preventScroll:true});front=calm?1:0;end=[0,0,1];ends();say('More than 1,000 levels are waiting in the game.');play('swell',.5,1.6);[0,4,7,12].forEach((s,i)=>play('pluck',.4,2**(s/12),.18+i*.05,.5))}
  function ends(){const r=more.firstChild.getBoundingClientRect(),e=el.getBoundingClientRect();end=[r.left-e.left+r.width/2,r.top-e.top+r.height/2,Math.min(r.height/3.25,r.width/5.6,230)]}   // where the burst goes
  const a=act(el,{board,lazy:()=>board.lazy&&sink<1&&!(end&&!calm),
    fit(){pile.fit();if(end)ends();if(!board.lv)board.load(BOARDS[at]);board.fit(a.d);board.fx=a.w/2;board.fy=a.h/2},
    step(dt){board.step(dt);pile.settle();if(end){frontV+=((1-front)*260-frontV*14)*dt;front+=frontV*dt}ray+=dt*board.ts*(calm?0:.05+board.heat*1.5);if(board.ready&&!board.hover){idle+=dt;if(idle>(played?5:.6))board.glow=board.lv.glow}else if(board.hover)board.glow=-1},
    draw(){start(a);const c=hot(board.heat),t=css(c),x=board.bx+board.S*board.W/2,y=board.by+board.S*board.H/2,far=Math.hypot(a.w,a.h)*1.2;g.fillStyle=t;g.fillRect(0,0,a.w,a.h);g.fillStyle='rgba(255,255,255,.09)';g.beginPath();for(let i=0;i<14;i++){const b=ray+i*TAU/14;g.moveTo(x,y);g.lineTo(x+Math.cos(b)*far,y+Math.sin(b)*far);g.lineTo(x+Math.cos(b+TAU/28)*far,y+Math.sin(b+TAU/28)*far)}g.fill();
      if(pile.c)g.drawImage(pile.c,0,a.h-170,a.w,170);board.draw(c);if(end)slam(end[0],end[1],end[2]*Math.max(0,front),'1,000+',-.07+(calm?0:Math.sin(clock*2.4)*.02),1e4,calm?0:clock*.12);if(board.flash>0){g.fillStyle=`rgba(255,255,255,${board.flash})`;g.fillRect(0,0,a.w,a.h)}
      if(t!==tone&&theme){tone=t;theme.content=t}}});
  wire(hit,el,board,()=>{played=true;idle=0});
}

// One of the game's towns, with its sky.
function place(o){const c=doc.createElement('canvas'),t=Town.build(o),k=c.getContext('2d'),y=k.createLinearGradient(0,0,0,o.line*o.dpr);c.width=t.width;c.height=t.height;y.addColorStop(0,css(o.P.top));y.addColorStop(1,css(o.P.low));k.fillStyle=y;k.fillRect(0,0,c.width,c.height);k.drawImage(t,0,0);return c}

/* ---------- the worlds ---------- each shows its own trick, one after the other, until someone takes over */
{
  const strip=$('strip'),tile=(k,s,v)=>{if(v===7)return bomb(k,s);block(k,s,v);k.translate(0,-s*.055);k.rotate(ANG[v]);glyph(k,s,false,false)};
  const worlds=all(strip,'.world').map((el,i)=>{
    const P=Town.place(i),lv=TRICKS[i];let scene=null,idle=0,shows=0,over=false;
    const board=new Board({popped(){total++},per:5,pace:[6,13],hold:1.5,most:110,caught:q=>q.y>a.h+30,place(W,H){const S=Math.floor(Math.min((a.w-34)/W,a.h*.47/H,66));this.wide=a.w*.46;return[S,(a.w-S*W)/2,a.h-22-S*H]},gone(n){if(!over||this.by===undefined)return;say(`All ${n} popped.`)},done(){this.load(lv);idle=0}});
    const a=act(el,{board,i,lazy:()=>board.lazy,get idle(){return idle},
      fit(){scene=place({w:a.w,h:a.h,dpr:a.d,line:a.h*.7,floor:a.h*4,s:1.2,P,block,tile});if(!board.lv)board.load(lv);board.fit(a.d);board.fx=a.w/2;board.fy=a.h/2},
      step(dt){board.step(dt);if(board.ready&&a.full&&!over)idle+=dt},
      draw(){start(a);g.drawImage(scene,0,0,a.w,a.h);board.draw(null);if(board.flash>0){g.fillStyle=`rgba(255,255,255,${board.flash*.8})`;g.fillRect(0,0,a.w,a.h)}},
      show(){shows++;idle=0;board.tap(board.grid[lv.start])},get shows(){return shows}});
    const hit=el.querySelector('.hit');wire(hit,el,board,()=>{idle=-3;over=true});hit.addEventListener('pointerenter',e=>{if(e.pointerType==='mouse')over=true});hit.addEventListener('pointerleave',()=>{over=false;idle=0});return a});
  // One at a time: whoever has waited longest goes next.
  act(strip,{cv:doc.createElement('canvas'),k:null,fit(){},draw(){},step(){if(calm)return;const l=worlds.filter(a=>a.seen);if(l.some(a=>a.board.mode==='fuse'||a.board.mode==='run'||a.board.mode==='won'))return;const n=l.filter(a=>a.full&&a.idle>1.1&&a.shows<4).sort((p,q)=>p.shows-q.shows||p.i-q.i)[0];if(n)n.show()}});
  const back=$('back'),on=$('on'),step=()=>worlds[1].el.offsetLeft-worlds[0].el.offsetLeft,ends=()=>{back.disabled=strip.scrollLeft<8;on.disabled=strip.scrollLeft>strip.scrollWidth-strip.clientWidth-8};
  for(const[b,v,q]of[[back,4,-1],[on,2,1]]){const c=doc.createElement('canvas'),k=c.getContext('2d');c.width=c.height=136;k.translate(68,68);tile(k,128,v);b.style.backgroundImage=`url(${c.toDataURL()})`;b.onclick=()=>{strip.scrollBy({left:q*step()*Math.max(1,Math.floor(strip.clientWidth/step())-1),behavior:calm?'auto':'smooth'});play('tick',.5,q<0?.8:1)}}
  back.parentNode.hidden=false;strip.addEventListener('scroll',ends,{passive:true});ends();
}

/* ---------- a Fizzling with feelings ---------- its feet are at x,y and it is T wide. eye: 0 shut to 1 open, and a bit more when amazed */
function fizz(k,x,y,T,o){
  const z=T/106,top=-T*.44,R=T*.172,ey=-T*.12,line=(w,c)=>{k.strokeStyle=c;k.lineWidth=w;k.stroke()},disc=(x,y,r,c)=>{k.fillStyle=c;k.beginPath();k.arc(x,y,r,0,TAU);k.fill()},q=o.sq||0;
  k.save();k.translate(x,y);k.rotate(o.tilt||0);k.scale(1+q*.6,1-q);k.translate(0,-T*.515);k.lineCap=k.lineJoin='round';
  if(o.up)for(const s of[-1,1]){k.save();k.scale(z,z);glove(k,s*(47+3*Math.sin(o.wave+s)),-70-9*o.up*(1+Math.sin(o.wave*1.3+s*1.4)),s*(.3+.22*Math.sin(o.wave+s)));k.restore()}   // hands up, over their heads
  k.beginPath();k.moveTo(3*z,top+4*z);k.bezierCurveTo(0,top-15*z,22*z,top-11*z,21*z,top-25*z);line(14*z,INK);line(7*z,'#e9b872');
  if(o.spark)for(const[m,c]of[[1.32,INK],[1,SUN],[.52,'#fff']]){k.fillStyle=c;starPath(k,21*z,top-31*z,17*z*o.spark*m*(1+.12*Math.sin(clock*37)),8,clock*7,.5);k.fill()}else{disc(21*z,top-27*z,8.5*z,INK);disc(21*z,top-27*z,5*z,css(mix([120,60,50],[255,190,80],o.ember||0)))}
  block(k,T,o.v);const e=o.joy?0:o.eye;
  for(const s of[-1,1]){const u=s*T*.192;
    if(e<.09){k.beginPath();if(o.joy)k.arc(u,ey+T*.055,T*.115,PI*1.13,PI*1.87);else k.arc(u,ey-T*.015,T*.115,PI*.13,PI*.87);line(T*.05,INK);continue}
    const r=R*Math.max(1,e),[lx,ly]=o.look,p=r*.6/Math.max(1,e*e);disc(u,ey,r+4.6*z,INK);disc(u,ey,r,'#fff');disc(u+lx*r*.36,ey+ly*r*.36,p,INK);disc(u+lx*r*.36-r*.2,ey+ly*r*.36-r*.24,r*.2,'#fff');disc(u+lx*r*.36+r*.17,ey+ly*r*.36+r*.2,r*.09,'#fff');
    if(e<1){const c=2*r*(1-e);k.save();k.beginPath();k.arc(u,ey,r+.5,0,TAU);k.clip();k.fillStyle=BIT[o.v][0];k.fillRect(u-r-1,ey-r-1,2*r+2,c);k.fillStyle=INK;k.fillRect(u-r-1,ey-r-1+c,2*r+2,4.6*z);k.restore()}}
  const m=o.mouth;
  if(m==='grin'){k.beginPath();k.moveTo(-T*.21,T*.115);k.quadraticCurveTo(0,T*.17,T*.21,T*.115);k.quadraticCurveTo(T*.16,T*.325,0,T*.325);k.quadraticCurveTo(-T*.16,T*.325,-T*.21,T*.115);k.closePath();line(5.5*z*1.8,INK);k.fillStyle='#5a1038';k.fill();k.save();k.clip();k.fillStyle='#ff6f91';k.beginPath();k.ellipse(0,T*.35,T*.14,T*.1,0,0,TAU);k.fill();k.restore()}
  else if(m==='o'){const h=o.gape??1;k.beginPath();k.ellipse(0,T*.2,T*(.05+.035*h),T*(.03+.075*h),0,0,TAU);line(5.5*z*1.8,INK);k.fillStyle='#5a1038';k.fill()}
  else{k.beginPath();if(m==='flat'){k.moveTo(-T*.09,T*.19);k.lineTo(T*.09,T*.19)}else k.arc(0,T*.1,T*.13,PI*.2,PI*.8);line(T*.045,INK)}
  k.restore();
}

/* ---------- lights out ---------- pull the cord, and they all hope it's their turn */
{
  const el=$('lamp'),cord=$('cord'),row=$('row'),hush=$('hush'),veil=doc.createElement('canvas'),vk=veil.getContext('2d'),WORDS=['Shh. They’re asleep.','They all want to be picked.','That’s what they wanted.'],GANG={3:[2,1,3],5:[4,2,1,3,9],7:[5,4,2,1,3,9,4]};
  let gang=[],T=100,floor=0,on=false,lit=0,flick=0,mode='sleep',due=[],after=0,heat=0,flash=0,shake=0,score=0,front=0,frontV=0,mouse=null;const fx={S:60,stars:[],rings:[],cubes:[]};
  const word=i=>{if(hush.textContent!==WORDS[i]){hush.textContent=WORDS[i];say(WORDS[i])}},labels=()=>gang.forEach(f=>{f.b.textContent=on?`Pop the ${f.name} one`:`Poke the ${f.name} one`;f.b.hidden=!f.on});
  const NAMES={1:'red',2:'yellow',3:'green',4:'pink',5:'white',9:'blue'};
  function line(){   // a group photo: the middle one in front, the others stepping back
    const n=a.w<620?3:a.w<1050?5:7,l=GANG[n],mid=(n-1)/2;floor=a.h-clamp(a.h*.11,56,110);const was=hush.textContent,low=Math.max(...WORDS.map(t=>{hush.textContent=t;return hush.offsetTop+hush.offsetHeight}));hush.textContent=was;T=clamp(Math.min(a.w/(n*(n>3?1.02:1.09)),(floor-low)/1.62),54,176);
    if(gang.length!==n){row.textContent='';gang=l.map((v,i)=>{const b=doc.createElement('button');b.type='button';row.append(b);const f={v,i,name:NAMES[v],b,on:true,y:0,vy:0,sq:0,sv:0,tilt:0,eye:0,eyeTo:0,look:[0,0],mouth:'flat',mood:'sleep',t:0,wake:0,next:0,blink:rand(1,4),p:rand(0,6)};b.addEventListener('click',()=>poke(f));return f})}
    gang.forEach((f,i)=>{const o=Math.abs(i-mid);f.T=T*[1.12,.98,.88,.8][o];f.x=a.w/2+(i-mid)*T*(n>3?.985:1.04)*(1-o*.022);f.f=floor-o*T*.13;f.b.style.cssText=`left:${f.x-f.T*.5}px;top:${f.f-f.T*1.3}px;width:${f.T}px;height:${f.T*1.36}px`});labels();
  }
  const mood=(f,m)=>{f.mood=m;f.t=0};
  function light(v){
    on=v;cord.setAttribute('aria-pressed',v);flick=0;play('ratchet',.8,v?.9:.7);play('thump',.35,1.6);word(on?1:0);if(mode==='going'||mode==='gone')return;mode=on?'awake':'sleep';for(const f of gang){if(on){f.wake=clock+.2+Math.abs(f.i-(gang.length-1)/2)*.15+rand(0,.12);if(calm){f.wake=0;mood(f,'beg')}}else mood(f,'doze')}labels();
  }
  cord.hidden=false;cord.onclick=()=>light(!on);
  function poke(f){
    if(!f.on||mode==='going'||mode==='gone')return;if(!on){if(f.mood==='sleep'){mood(f,'peek');play('boing',.35,1.5)}return}if(f.y<-T*2)return;
    mode='going';score=0;const n=gang.length,order=gang.slice().sort((p,q)=>Math.abs(p.i-f.i)-Math.abs(q.i-f.i)||p.i-q.i);let t=.34;due=order.map((q,i)=>{const d={f:q,at:t,last:i===n-1};t+=i===n-2?.95:.2-.012*i;return d});for(const q of gang)mood(q,'joyful');f.spark=1;play('ratchet',.6,.8);
  }
  function blow(f,last){
    f.on=false;f.spark=0;score++;total++;const S=f.T,x=f.x,y=f.f+f.y-S*.5,n=gang.length;fx.stars.push({x,y,t:0,d:.24,r:S*1.02,a:rand(0,6),c:BIT[f.v][0]});fx.rings.push({x,y,t:0,r:S*(last?6:2.4),w:S*.2});heat=.25+.75*score/n;if(!calm)shake=Math.min(1,shake+.3);
    for(let i=0;i<(calm?6:20);i++){const b=rand(0,TAU),v=rand(140,760);fx.cubes.push({x,y,vx:Math.cos(b)*v,vy:Math.sin(b)*v-300,r:rand(0,6),vr:rand(-12,12),z:S*rand(.09,.17),v:f.v,t:0})}
    for(const q of gang)if(q.on){q.sv-=3.4/Math.max(1,Math.abs(q.i-f.i));q.vy-=T*1.1}
    N=n;note(score-1,.55);play('pop',.6,1+.35*heat);play('thump',.6,1.1);f.b.hidden=true;
    if(last){mode='gone';after=2.3;flash=calm?0:.9;shake=calm?0:1;front=calm?1:1.9;frontV=0;play('boom',1);[0,4,7,12,16,19,24].forEach((s,i)=>play('pluck',.4,2**(s/12)*.5,.05+i*.022,.5));word(2)}
  }
  const a=act(el,{get gang(){return gang},get mode(){return mode},lazy:()=>!on&&lit<.01&&!fx.cubes.length&&!(mouse&&clock-mouse[2]<6),
    fit(){veil.width=Math.max(1,a.w/3|0);veil.height=Math.max(1,a.h/3|0);line()},
    away(){mouse=null},
    step(dt){
      flick+=dt;const want=on?calm?1:flick<.07?.8:flick<.15?.15:1:0;lit+=(want-lit)*Math.min(1,dt*(flick<.15?60:on?14:9));flash=Math.max(0,flash-dt*3.6);shake=Math.max(0,shake-dt*2.2);
      if(mode==='going')for(const d of due)if(d.at>0&&(d.at-=dt)<.16){if(d.last&&d.at>0&&!d.told){d.told=true;play('swell',.7,2.2)}d.f.spark=Math.max(d.f.spark||0,.01);if(d.at<=0)blow(d.f,d.last)}
      if(mode==='gone'){frontV+=((1-front)*300-frontV*17)*dt;front+=frontV*dt;if((after-=dt)<=0){mode=on?'awake':'sleep';for(const f of gang){f.on=true;f.y=calm?0:-(floor+60+Math.abs(f.i-(gang.length-1)/2)*90);f.vy=0;f.sq=0;mood(f,on?'beg':'sleep')}labels();word(on?1:0)}}
      heat+=((mode==='going'||mode==='gone'&&after>1.2?heat:0)-heat)*Math.min(1,dt*3);
      for(const f of gang){if(!f.on)continue;f.t+=dt;const m=f.mood,G=T*15;
        if(f.wake&&clock>f.wake&&on){f.wake=0;mood(f,'stir');f.sv-=2.2;play('pluck',.16,2+f.i*.12,0,.4)}
        if(f.y<0||f.vy<0){f.vy+=G*dt;f.y+=f.vy*dt;if(f.y>=0){f.y=0;f.sv+=clamp(f.vy/T*.45,.6,5);if(f.vy>T*5)play('thump',.25,1.7);f.vy=0}}
        f.sv+=(-f.sq*260-f.sv*15)*dt;f.sq=clamp(f.sq+f.sv*dt,-.26,.4);
        let look=[0,0],e=1,mouth='grin',tilt=0;f.joy=false;f.up=0;f.gape=1;
        if(m==='sleep'){e=0;mouth=f.v===1?'o':'flat';const b=calm?0:Math.sin(clock*1.7+f.p);f.gape=.35+.35*b;if(!calm)f.sq+=(-b*.035-f.sq)*Math.min(1,dt*4);tilt=(f.i%2?1:-1)*.05}
        else if(m==='doze'){e=f.t<.5?.55:0;mouth='o';f.gape=f.t<.5?1.5:.3;if(f.t>.9)mood(f,'sleep')}
        else if(m==='peek'){e=f.t>.12&&f.t<1.1?.5:0;look=[Math.sin(f.t*5)*.8,0];mouth='flat';if(f.t>1.3)mood(f,'sleep')}
        else if(m==='stir'){look=[0,-.9];if(f.t<.42){e=.3;mouth='flat'}else if(f.t<.5)e=.02;else if(f.t<1.15){e=1.16;mouth='o'}else mood(f,'beg')}
        else{if(mouse&&clock-mouse[2]<4){const dx=mouse[0]-f.x,dy=mouse[1]-(f.f+f.y-f.T*.62),d=Math.hypot(dx,dy)||1,s=Math.min(1,d/(f.T*.7));look=[dx/d*s,dy/d*s]}else look=[Math.sin(clock*.9+f.p*2)*.75,-.25-.3*Math.sin(clock*.6+f.p)];
          e=1.06;if((f.blink-=dt)<.11)e=.02;if(f.blink<0)f.blink=rand(1.4,4.6);tilt=calm?0:Math.sin(clock*3+f.p)*.045;f.up=mode==='awake'&&(f.i+Math.floor(clock*.45))%3===0?1:0;
          if(mode==='awake'&&!calm&&f.y===0&&(f.next-=dt)<0){f.next=rand(.25,1.5);f.vy=-T*rand(2.6,4.6);f.sv-=1.5}
          if(m==='joyful'){f.joy=f.t>.1;f.up=1;if(!calm&&f.y===0&&f.t>.05)f.vy=-T*3.4;const d=due.find(d=>d.f===f);if(d&&d.last&&score===gang.length-1){f.joy=false;e=1.2;const p=gang[f.i-1]||gang[f.i+1];look=[p.x<f.x?-1:1,.1];mouth='o'}}}
        f.eye+=(e-f.eye)*Math.min(1,dt*22);f.tilt+=(tilt-f.tilt)*Math.min(1,dt*8);for(const i of[0,1])f.look[i]+=(look[i]-f.look[i])*Math.min(1,dt*14);f.mouth=mouth;if(f.spark)f.spark=Math.min(1.3,f.spark+dt*7)}
      for(const s of fx.stars)s.t+=dt;fx.stars=fx.stars.filter(s=>s.t<s.d);for(const s of fx.rings)s.t+=dt;fx.rings=fx.rings.filter(s=>s.t<.4);for(const q of fx.cubes){q.vy+=1500*dt;q.x+=q.vx*dt;q.y+=q.vy*dt;q.r+=q.vr*dt}fx.cubes=fx.cubes.filter(q=>q.y<a.h+40)},
    draw(){
      start(a);const{w,h}=a,cx=w/2,horizon=floor-T*.62,s=shake*shake*12,warm=clamp(heat*1.7,0,1),wall=mix([24,14,74],mix([139,28,176],hot(heat*.86),warm),lit),high=mix([15,8,52],mix([84,18,140],hot(Math.max(0,heat*.86-.26)),warm),lit),ember=f=>.5+.5*(calm?.6:Math.sin(clock*1.7+f.p));g.translate(rand(-s,s),rand(-s,s));
      const sky=g.createLinearGradient(0,0,0,horizon);sky.addColorStop(0,css(high));sky.addColorStop(1,css(wall));g.fillStyle=sky;g.fillRect(-20,-20,w+40,horizon+21);g.fillStyle=css(mix(high,wall,.4));g.fillRect(-20,horizon,w+40,h-horizon+20);g.fillStyle='rgba(23,11,59,.35)';g.fillRect(-20,horizon-2,w+40,3);
      const top=cord.offsetHeight*.515,from=cord.offsetWidth*.33,wide=Math.min(w*.6,T*5),foot=floor+T*.06,cone=g.createLinearGradient(0,top,0,foot+T*.4);cone.addColorStop(0,`rgba(255,236,160,${.8*lit})`);cone.addColorStop(.45,`rgba(255,232,170,${.34*lit})`);cone.addColorStop(1,`rgba(255,232,170,${.24*lit})`);g.fillStyle=cone;g.beginPath();g.moveTo(cx-from,top);g.lineTo(cx-wide,foot);g.ellipse(cx,foot,wide,T*.4,0,PI,0,true);g.lineTo(cx+from,top);g.closePath();g.fill();
      const back=gang.slice().sort((p,q)=>p.f-q.f);for(const f of back)if(f.on){const u=clamp(1+f.y/(T*3),.25,1);g.fillStyle=`rgba(23,11,59,${.42*u})`;g.beginPath();g.ellipse(f.x,f.f+f.T*.01,f.T*.52*u,f.T*.1*u,0,0,TAU);g.fill()}
      for(const f of back)if(f.on)fizz(g,f.x,f.f+f.y,f.T,{v:f.v,sq:f.sq,tilt:f.tilt,eye:f.eye,look:f.look,mouth:f.mouth,gape:f.gape,joy:f.joy,up:f.up,wave:clock*9+f.p,spark:f.spark>.02?f.spark:0,ember:ember(f)});
      if(lit<.985){   // the dark is a sheet laid over everything, with holes where something glows
        const q=veil.width/w,hole=(x,y,r,b)=>{const c=vk.createRadialGradient(x*q,y*q,0,x*q,y*q,r*q);c.addColorStop(0,`rgba(0,0,0,${b})`);c.addColorStop(.4,`rgba(0,0,0,${b*.55})`);c.addColorStop(1,'rgba(0,0,0,0)');vk.fillStyle=c;vk.fillRect((x-r)*q,(y-r)*q,2*r*q,2*r*q)};
        vk.globalCompositeOperation='copy';vk.fillStyle=`rgba(10,5,42,${.93*(1-lit)})`;vk.fillRect(0,0,veil.width,veil.height);vk.globalCompositeOperation='destination-out';for(const f of gang)if(f.on)hole(f.x+f.T*.2,f.f-f.T*1.12,f.T*(1.05+.25*ember(f)),.5+.32*ember(f));if(mouse&&clock-mouse[2]<6)hole(mouse[0],mouse[1],Math.max(120,T*1.5),.62);hole(cx+cord.offsetWidth*.18,cord.offsetHeight*.8,cord.offsetWidth*.5,.75);
        g.imageSmoothingEnabled=true;g.drawImage(veil,-20,-20,w+40,h+40);g.globalCompositeOperation='lighter';for(const f of gang)if(f.on){const x=f.x+f.T*.2,y=f.f-f.T*1.2,r=f.T*.55*(.8+.35*ember(f)),c=g.createRadialGradient(x,y,0,x,y,r);c.addColorStop(0,`rgba(255,170,60,${.8*(1-lit)*(.45+.55*ember(f))})`);c.addColorStop(.35,`rgba(255,120,30,${.3*(1-lit)*(.45+.55*ember(f))})`);c.addColorStop(1,'rgba(255,110,20,0)');g.fillStyle=c;g.fillRect(x-r,y-r,2*r,2*r)}g.globalCompositeOperation='source-over';
        if(!on)for(const f of gang)if(f.on&&f.mood==='sleep'&&(f.v===1||gang.length>3&&f.i===gang.length-1))for(let i=0;i<3;i++){const u=calm?.3+i*.25:(clock*.32+i/3+f.p)%1,z=f.T*(.13+.2*u);g.globalAlpha=Math.sin(u*PI)*.9*(1-lit);g.font=`400 ${z}px "Bowlby One",Impact,sans-serif`;g.textAlign='center';g.fillStyle='#b8c2ff';g.fillText('z',f.x+f.T*(.34+.42*u+.07*Math.sin(u*7)),f.f-f.T*(1.16+.75*u))}g.globalAlpha=1}
      puffs(fx);for(const q of fx.cubes){g.save();g.translate(q.x,q.y);g.rotate(q.r);g.fillStyle=INK;g.fillRect(-q.z/2-2,-q.z/2-2,q.z+4,q.z+4);g.fillStyle=BIT[q.v][0];g.fillRect(-q.z/2,-q.z/2,q.z,q.z);g.restore()}
      if(mode==='gone')slam(cx,floor-T*.9,Math.min(T*1.05,h*.2)*front,'×'+gang.length,-.07,Math.min(w*.44,T*2),calm?0:clock*.12);if(flash>0){g.fillStyle=`rgba(255,255,255,${flash})`;g.fillRect(-20,-20,w+40,h+40)}
    }});
  el.addEventListener('pointermove',e=>{const r=el.getBoundingClientRect();mouse=[e.clientX-r.left,e.clientY-r.top,clock]},{passive:true});el.addEventListener('pointerdown',e=>{const r=el.getBoundingClientRect();mouse=[e.clientX-r.left,e.clientY-r.top,clock]},{passive:true});
}

/* ---------- the end of the ride ---------- you and two friends from the game's home page (web/js/stage.js), in front of the trophy. Tap yourself and off you go. The sky is drawn here, so that
   its rays turn. The ground and the clouds are pictures (site/pictures, made by tools/art/soon.py), and like everybody on the stage they are sent for when it is about a screen away. If one of
   them doesn't come, the drawn town stands in, with you on a rocket */
{
  const el=$('soon'),go=$('launch'),tally=$('tally'),n=9,P=Town.PLACES[n],tile=(k,s,v)=>{if(v===7)return bomb(k,s);block(k,s,v);k.translate(0,-s*.055);k.rotate(ANG[v]);glyph(k,s,false,false)},pals=[0,1].map(()=>({at:-9,joy:0,rest:0,leap:null,land:1,leanV:0,want:'',wink:0,own:{cheer:0,up:0,dent:0,lean:0,face:'',look:[0,0],mind:0}}));
  let o={x:0,w:1,h:1,floor:1,s:1,u:1,sides:[0,0],high:[0,0]},line=0,scene=null,town=null,curtain=0,waited=0,since=0,fly=0,off=false,back=0,hop=0,hopV=0,joy=0,thud=0,sky=[],dust=[],next=1,gaze=[0,0],aim=[0,0],held=0,seen=false,round=0,fall=false,landed=-9,mouse=null,spin=0,whirl=0,quake=0;
  const drawn=()=>place({w:a.w,h:a.h,dpr:a.d,line,floor:o.floor,s:o.s,P,block,tile}),cup={y:0,v:0,a:0,w:0},fresh=t=>mouse&&clock-mouse[2]<t;

  /* the scene. Its pictures are measured in the pixels they were rendered in, from your feet: the ground reaches from 992 above them to 308 below, the horizon is 740 above, and the trophy
     stands 584 above. There are two of the ground, one for phones and one for windows that one is too narrow for. In a window that is wider still, the sides are its reflection */
  const WIDE={ground:1080,'ground-wide':4096},CUP=[572,577],PUFF=[408,216],mine={},pic=n=>mine[n]||(mine[n]=Stage.pic(n));
  const lie=()=>{const y=o.floor-3*o.s,z=Math.max(o.s*136/436,y/1792),reach=a.w/1080,far=reach>z*1.12,[one,two]=far?['ground-wide','ground']:['ground','ground-wide'],p=pic(one),q=mine[two];return{y,q:far?z:Math.max(z,reach),name:q&&q.ok&&!p.ok||far&&p.bad?two:one}};   // y: your feet, q: how big it all is, name: which ground. Until the right one is here, the other will do
  // Whatever doesn't move is drawn once, on a sheet as sharp as the screen. put() lays it down on whole pixels, which takes a slow phone next to no time, above all if nothing shines through (solid)
  const sheet=(w,h,solid)=>{const c=doc.createElement('canvas'),k=c.getContext('2d',{alpha:!solid});c.width=Math.max(1,Math.ceil(w*a.d));c.height=Math.max(1,Math.ceil(h*a.d));k.scale(a.d,a.d);k.imageSmoothingQuality='high';return[c,k]},whole=v=>Math.round(v*a.d)/a.d,put=(c,x,y)=>g.drawImage(c,whole(x),whole(y),c.width/a.d,c.height/a.d);
  const build=top=>{
    const{y,q,name}=lie(),w=WIDE[name]*q,x=a.w/2-w/2,top1=Math.floor(y-992*q),top2=Math.floor(y-792*q),[hills,k1]=sheet(a.w,top2-top1),[floor,k2]=sheet(a.w,a.h-top2+14,true),more=Math.ceil(Math.max(0,x)/w),foot=y-584*q,f=Math.min(q*clamp((foot-top)/(CUP[1]*q),.5,1),a.w*.94/CUP[0]),[mark,m]=sheet(CUP[0]*f,CUP[1]*f);
    for(const[k,top]of[[k1,top1],[k2,top2]])for(let i=-more;i<=more;i++){k.save();k.translate(x+i*w+(i&1?w:0),y-992*q-top);k.scale(i&1?-1:1,1);k.drawImage(pic(name).el,-.5,0,w+1,1300*q);k.restore()}   // the sky shines through the upper part
    m.drawImage(pic('mark-'+n).el,0,0,CUP[0]*f,CUP[1]*f);return{name,hills,top1,floor,top2,mark,foot,f,puffs:[0,1,2,3].map(i=>{const p=pic('clouds').el,w=p.naturalWidth/2,h=p.naturalHeight/2,[W,H]=PUFF.map(v=>v*q),[c,k]=sheet(W,H);k.drawImage(p,i%2*w,(i>>1)*h,w,h,0,0,W,H);return{c,w:W,h:H}})}};
  // The sky, from the red at the top to the sun behind the trophy. The clouds sway where they leave the words and the trophy alone: beside the heading if there's room, or above it, and at both sides above the hills
  let air=null;const breathe=()=>{const{y,q}=lie(),hz=y-740*q,low=Math.ceil(y-801*q)+14,cy=y-670*q,far=Math.hypot(a.w/2,cy)*1.05,[sky,k]=sheet(a.w,low,true),deep=k.createLinearGradient(0,0,0,hz),glow=k.createRadialGradient(a.w/2,cy,0,a.w/2,cy,900*q),beam=a.k.createRadialGradient(a.w/2,cy,0,a.w/2,cy,far);   // low: the hills begin above that
    for(const[t,c]of[[0,P.top],[.42,[222,74,54]],[.78,[250,146,48]],[1,P.low]])deep.addColorStop(t,css(c));for(const[t,v]of[[0,'226,120,.75'],[.45,'205,90,.28'],[1,'190,70,0']])glow.addColorStop(t,`rgba(255,${v})`);for(const c of[deep,glow]){k.fillStyle=c;k.fillRect(0,0,a.w,low+1)}for(const[t,v]of[[0,.1],[.22,.2],[.5,.18],[1,.03]])beam.addColorStop(t,`rgba(255,255,255,${v})`);
    const words=doc.createRange();words.selectNodeContents(el.querySelector('.shout'));const r=words.getBoundingClientRect(),up=el.getBoundingClientRect().top,free=(a.w-r.width)/2,w=PUFF[0]*q,inner=(CUP[0]/2+50)*q,room=a.w/2-inner,down=t=>lerp(r.bottom-up,hz-190*q,t),mid=(r.top+r.bottom)/2-up,clouds=[];
    for(const m of[-1,1]){const add=(i,x,y,z)=>clouds.push({i,x:a.w/2+m*x,y,z,p:clouds.length*1.7}),l=m<0;if(free>w*.5)add(l?0:1,a.w/2-free*.5,mid+(l?16:-22),clamp(free/w/1.2,.5,1));else if(!l)add(2,a.w*.36,(r.top-up)*.62,.55);if(room>w*2.2){const x=Math.max(inner+room*(l?.36:.27),236+w*.34);if(x<inner+room*.55)add(l?2:3,x,down(l?.44:.62),l?.68:.6);add(l?3:0,inner+room*(l?.93:.80),down(l?1:.72),l?.72:.86)}else add(l?3:1,a.w/2-room*.2,down(l?.74:.42),l?.82:.7)}
    air={hz,low,cy,far,q,sky,beam,clouds}};
  const heaven=()=>{const{low,cy,far,q}=air,t=calm?0:clock;put(air.sky,0,0);g.save();g.beginPath();g.rect(0,0,a.w,low);g.clip();g.fillStyle=air.beam;g.beginPath();for(let i=0;i<13;i++){const b=spin+i*TAU/13;g.moveTo(a.w/2,cy);g.lineTo(a.w/2+Math.cos(b)*far,cy+Math.sin(b)*far);g.lineTo(a.w/2+Math.cos(b+PI/13)*far,cy+Math.sin(b+PI/13)*far)}g.fill();g.restore();
    if(scene){g.globalAlpha=curtain;for(const c of air.clouds){const p=scene.puffs[c.i],w=p.w*c.z,h=p.h*c.z;g.drawImage(p.c,c.x-w/2+Math.sin(t*(.34+.03*c.i)+c.p)*34*q,c.y-h/2+Math.sin(t*.5+c.p*2)*5*q,w,h)}g.globalAlpha=1}};

  /* fireworks. at: 0 in the sky, behind the hills, 1 behind the three of you, 2 in front of everybody */
  const work=(x,y,t,r,at)=>sky.push({x,y,t,r,at,a:rand(0,6),c:1+Math.random()*4|0}),rise=(x,t)=>work(x,rand(.12,.8)*(air.hz-170*air.q),t,rand(42,80)*clamp(o.s,.8,1.45),0),aside=()=>a.w/2+(Math.random()<.5?-1:1)*rand(.12,.46)*Math.min(a.w,1900);
  const burst=f=>{const c=BIT[f.c];if(f.t<0){const u=-f.t/.7,y=lerp(f.y,town?line:air.hz,u*u);g.lineCap='round';g.strokeStyle='rgba(255,255,255,.75)';g.lineWidth=3;g.beginPath();g.moveTo(f.x,y);g.lineTo(f.x,y+16+30*u);g.stroke();return}
    const u=f.t/.95,k=1-(1-u)**3,r=f.r*k;if(u<.3){const q=f.r*(.3+.5*k);for(const[m,q2]of[[1.17,INK],[1,PAPER],[.6,c[0]]]){g.fillStyle=q2;starPath(g,f.x,f.y,q*m,9,f.a);g.fill()}}g.save();g.globalAlpha*=Math.min(1,(1-u)*3.5);for(let i=0;i<16;i++){const b=f.a+i*TAU/16,m=r*(i%2?1:.62),d=(1-u)*f.r*.17+1,e=Math.min(1.5,d*.3),x=f.x+Math.cos(b)*m,y=f.y+Math.sin(b)*m+u*u*26;g.fillStyle=INK;g.fillRect(x-d/2-e,y-d/2-e,d+2*e,d+2*e);g.fillStyle=i%2?c[0]:SUN;g.fillRect(x-d/2,y-d/2,d,d)}g.restore()};
  const smoke=(l,fast,up)=>{for(let i=0;i<l;i++){const s=i%2?1:-1;dust.push({x:o.x+s*rand(.15,.5)*o.u,y:o.floor-rand(0,.06)*o.u,vx:s*rand(.4,1)*fast*o.s,vy:-rand(.2,1)*up*o.s,t:-rand(0,.05),d:rand(.5,.85),z:rand(.22,.44),i:i%4})}};

  /* the two behind him, from the moment he lights up until he's back: they stare after him, hop and wave for as long as he's gone, look up when he comes down, and the landing throws them in the
     air. Everything glides from one thing to the next. Nobody starts a hop that wouldn't be over when he lands, so there's nothing to snap back from */
  const friends=dt=>{
    const gone=off&&fly>.21,due=fall?(hopV+Math.sqrt(hopV*hopV+30*hop))/15:9,high=scene?hop*46+Stage.lift(fly):0,party=gone||fall||clock-landed<.55,sight=gone&&high*o.s<o.floor||fall&&due<.6,busy=off||party;   // due: how long until he lands. sight: he can be seen
    pals.forEach((p,i)=>{const m=p.own,side=i?1:-1,want=!party?'':sight?'wow':'laugh',x=busy?0:mouse?mouse[0]-o.x:0,y=busy?high*o.s+o.u*.14:mouse?o.floor-o.u*(.3+.55)-mouse[1]:0,dx=x-side*o.sides[i],l=Math.hypot(dx,y)||1,far=Math.min(1,l/(o.u*.5))/l;   // his eyes, or where you point
      m.cheer=calm?+party:clamp(m.cheer+(party?dt*7:-dt*2.6),0,1);m.mind+=((busy||fresh(2.5)?1:0)-m.mind)*Math.min(1,dt*(party?12:5));m.look[0]+=(dx*far-m.look[0])*Math.min(1,dt*12);m.look[1]+=(-y*far-m.look[1])*Math.min(1,dt*12);
      if(want!==p.want){p.want=want;p.wink=calm?0:.07}m.face=(p.wink-=dt)>0?'half':want;if(calm)return;
      p.leanV+=(-m.lean*240-p.leanV*13)*dt;m.lean+=p.leanV*dt;p.land=Math.min(1,p.land+dt/.18);m.dent=Math.sin(p.land*PI);
      if(p.leap){const l=p.leap,q=(l.t+=dt)/l.d;m.up=q>0&&q<1?l.h*4*q*(1-q):0;if(q>=1){p.leap=null;p.land=0;p.rest=.08}}else if(gone&&high>200&&(p.rest-=dt)<0||fall&&due>.62&&(p.rest-=dt)<0)p.leap={t:-.05*i,d:.42+.05*i,h:.15}});
  };
  const jolt=(v,h)=>pals.forEach((p,i)=>{p.leanV+=(i?1:-1)*v;if(h)p.leap={t:-.03-.03*i,d:.5+.03*i,h}});   // what the take-off and the landing do to them
  // Off he goes, and the whole stage feels it when he lands
  const blast=()=>{jolt(1.5);whirl=1;cup.w+=.35;smoke(10,330,70)},crash=()=>{fall=false;landed=clock;jolt(1.1,.21);if(!scene)return;quake=1;cup.v=230;cup.w+=(Math.random()<.5?-1:1)*.75;smoke(10,430,40);for(const t of[-.12,-.3,-.5])rise(aside(),t);play('latch',.35,.9,.24)};

  const a=act(el,{get fly(){return fly},get friends(){return pals.map(p=>p.own)},get scene(){return scene?'pictures':town?'drawn':''},get trophy(){return scene&&[scene.foot-CUP[1]*scene.f,scene.foot]},get up(){return[hop,...pals.map(p=>p.joy)]},hit:(x,y)=>Stage.hit(o,x,y),
    fit(){
      const top=Math.max(...all(el,'.shout,.badges').map(e=>e.getBoundingClientRect().bottom))-el.getBoundingClientRect().top+66,floor=a.h-clamp(a.h*.11,58,104),s=clamp(Math.min(Math.min(a.w,700)*.00272,(floor-top)/290),.5,1.8);   // the count of what you've popped goes under the heading, and the trophy under that
      line=floor-112*s;o={x:a.w/2,w:a.w,h:a.h,floor,s};Object.assign(o,Stage.plan(o,a.w,[[],[]]));breathe();o.set=[lie().name,'clouds','mark-'+n];scene=Stage.ready(n,o)?build(top):null;town=!scene&&town?drawn():null},
    step(dt){
      if(!seen){seen=true;since=clock}if(total){tally.hidden=false;const t=`You’ve popped ${total.toLocaleString('en')} on the way down.`;if(tally.textContent!==t)tally.textContent=t}
      if(scene){if(lie().name!==scene.name)refit(a);if(!curtain&&!calm){hop=4;hopV=0;since=clock;round=0}curtain=Math.min(1,curtain+dt*4)}else if(!town){waited+=dt;if(Stage.ready(n,o))refit(a);else if(waited>4||Stage.missing(n,o))town=drawn()}
      if(hop>0||hopV>0){hopV-=15*dt;hop+=hopV*dt;if(hop<=0){hop=0;if(hopV<-1.6)thud=1;if(hopV<-3)play('thump',.4,1.2);if(fall)crash();hopV=hopV<-1.6?Math.min(2.6,-hopV*.36):0}}
      thud=Math.max(0,thud-dt*5.5);const glad=(q,yes)=>calm?+yes:clamp(q+(yes?dt*10:-dt*4.2),0,1);joy=glad(joy,hop>0||hopV>0);for(const p of pals)p.joy=glad(p.joy,clock-p.at<.5);
      round+=dt;friends(dt);if(off){const low=fly<.21;fly=Math.min(1,fly+dt/1.05);if(low&&fly>=.21&&!calm)blast();if(!calm&&fly<1&&(next-=dt*20)<0){next=1;const e=fly*fly,[x,y]=scene?[(clock*20&1?-1:1)*rand(40,90),Stage.lift(fly)-rand(60,170)]:[e*150-60,40+e*1250];work(o.x+x*o.s,o.floor-y*o.s,0,rand(30,52),1)}
        if(fly===1&&(back+=dt)>.6){off=false;fly=back=0;next=1.5;if(calm)landed=clock;else{fall=true;round=3.2;hop=scene?o.floor/(46*o.s)+4:1.25;hopV=scene?-9:0}}}   // and down again, out of the sky. The next time they wave by themselves is a while after that
      else if(!calm&&(next-=dt)<0){next=rand(1.1,2.3);rise(aside(),-.7)}
      if(fresh(2.5)){const x=mouse[0]-o.x,y=mouse[1]-o.floor+o.u*.8,d=Math.max(o.u*.6,Math.hypot(x,y));aim=[x/d,y/d];held=.3}else if((held-=dt)<0){held=rand(1.1,2.8);aim=pick([[0,0],[.2,.9],[.8,-.5],[-.8,-.2],[.5,.4]])}for(const i of[0,1])gaze[i]+=(aim[i]-gaze[i])*Math.min(1,dt*9);for(const f of sky)f.t+=dt;sky=sky.filter(f=>f.t<.95);
      if(calm)return;whirl*=1-Math.min(1,dt*1.3);spin+=dt*(.03+.9*whirl);quake=Math.max(0,quake-dt*3.4);for(const q of dust)if((q.t+=dt)>0){q.x+=q.vx*dt;q.y+=q.vy*dt;q.vx*=1-Math.min(1,dt*3.2)}dust=dust.filter(q=>q.t<q.d);
      if(cup.y>0||cup.v>0){cup.v-=1500*dt;cup.y+=cup.v*dt;if(cup.y<=0){cup.y=0;cup.v=cup.v<-90?-cup.v*.34:0}}cup.w+=(-cup.a*190-cup.w*6)*dt;cup.a+=cup.w*dt},
    draw(){
      start(a);const show=q=>{for(const f of sky)if(f.at===q)burst(f)},t=calm?0:clock-since,z=clock%3.9;
      if(town){g.drawImage(town,0,0,a.w,a.h);Town.hero(g,{x:o.x,y:o.floor,s:o.s,t:calm?0:clock,v:1,fly,pad:off?clamp(1-fly*4,0,1):1,hop,beat:calm?0:clock*1.45,wave:1,look:gaze,blink:calm||z>.17?0:Math.sin(z/.17*PI),block,rr});for(const f of sky)burst(f);return}
      heaven();show(0);if(curtain<1){g.fillStyle=P.near;g.fillRect(0,air.low,a.w,a.h-air.low)}if(!scene)return;
      const{mark,foot,f}=scene,w=CUP[0]*f,h=CUP[1]*f,rx=o.u*1.9;g.save();g.translate(0,whole(quake*quake*5*o.s*Math.sin(clock*70)));g.globalAlpha=curtain;put(scene.hills,0,scene.top1);put(scene.floor,0,scene.top2);
      g.save();g.translate(whole(o.x+(fly>.21&&fly<.6?rand(-1.3,1.3)*o.s:0)),whole(foot-cup.y*o.s));if(Math.abs(cup.a)>.0004)g.rotate(cup.a);put(mark,-w/2,-h);const tw=calm?0:Math.sin(clamp((clock%5.3)/.6,0,1)*PI);if(tw>0){g.fillStyle=PAPER;starPath(g,-w*.31,-h*.86,34*o.s*tw,4,clock*1.4,.2);g.fill()}g.restore();g.globalAlpha=1;
      const lit=Math.sin(clamp((fly-.17)/.42,0,1)*PI);if(lit>0){g.save();g.translate(o.x,o.floor);g.scale(1,.3);const c=g.createRadialGradient(0,0,0,0,0,rx);c.addColorStop(0,`rgba(255,240,150,${.85*lit})`);c.addColorStop(.4,`rgba(255,190,60,${.4*lit})`);c.addColorStop(1,'rgba(255,150,40,0)');g.fillStyle=c;g.fillRect(-rx,-rx,2*rx,2*rx);g.restore()}
      show(1);Stage.cast(g,{...o,v:1,t,beat:t*1.45,look:gaze,hop,joy,thud,pals:pals.map(p=>({at:clock-p.at,joy:p.joy,own:p.own})),fly,down:0,dim:curtain,round:calm?0:round,shade:fall?clamp(1-hop/7,0,1):1});
      for(const q of dust)if(q.t>0){const u=q.t/q.d,p=scene.puffs[q.i],w=p.w*q.z*(.55+.75*u);g.globalAlpha=(1-u)**1.3;g.drawImage(p.c,q.x-w/2,q.y-w*p.h/p.w*.6,w,w*p.h/p.w)}g.globalAlpha=1;g.restore();show(2)}});
  new IntersectionObserver((l,me)=>{if(l.some(e=>e.isIntersecting)){me.disconnect();refit(a)}},{rootMargin:'900px 0px'}).observe(el);   // refit asks for the pictures
  el.addEventListener('pointermove',e=>{if(e.pointerType==='mouse'){const r=el.getBoundingClientRect();mouse=[e.clientX-r.left,e.clientY-r.top,clock]}},{passive:true});
  go.hidden=false;go.addEventListener('click',e=>{const r=el.getBoundingClientRect(),x=e.clientX-r.left,y=e.clientY-r.top;let who=!e.detail?0:scene?Stage.hit(o,x,y):Math.hypot(x-o.x,y-(o.floor-120*o.s))>150*o.s?-1:0;if(!who&&(off||fall)){if(!e.detail)return;who=-1}   // nobody there right now
    if(who>0){const p=pals[who-1];if(clock-p.at>.64){p.at=clock;play('boing',.4,rand(1.5,1.75))}return}   // a friend
    if(who<0){work(x,y,0,rand(46,72)*clamp(o.s,.8,1.45),2);play('pop',.6,rand(.9,1.2));play('pluck',.4,2**(pick(PEN)/12),0,.4);mouse=[x,y,clock];return}
    off=true;back=0;hop=hopV=0;next=0;play('swell',.7,1.25);play('thump',.5,1.1);play('whiff',.6,.8)});
}

/* ---------- one more ---------- asleep in the corner of the last line. It wakes up if you insist */
{
  const b=doc.createElement('button'),c=doc.createElement('canvas');b.type='button';b.id='nap';b.setAttribute('aria-label','A Fizzling, asleep');c.className='stage';b.append(c);doc.querySelector('footer').append(b);let nudges=0,t=9,gone=false;const fx={S:30,stars:[],rings:[]},f={sq:0,sv:0,eye:0};
  const a=act(b,{step(dt){t+=dt;if(gone){for(const s of fx.stars)s.t+=dt;fx.stars=fx.stars.filter(s=>s.t<s.d);if(t>6){gone=false;nudges=0;t=9}return}f.sv+=(-f.sq*260-f.sv*15)*dt;f.sq+=f.sv*dt;const e=t<1.1&&nudges?.45+.3*(nudges>1):0;f.eye+=(e-f.eye)*Math.min(1,dt*16);if(nudges>2&&t>.5){gone=true;t=0;total++;fx.stars.push({x:a.w*.46,y:a.h*.62,t:0,d:.3,r:a.w*.44,a:1,c:BIT[4][0]});play('pop',.7,1.2);play('thump',.6,1.1);say('Pop.')}},
    draw(){start(a);g.clearRect(0,0,a.w,a.h);if(gone){puffs(fx);return}const T=a.w*.66,s=calm||t<1.2?0:Math.sin(clock*1.7)*.03;fizz(g,a.w*.46,a.h-4,T,{v:4,sq:f.sq+s,tilt:.06,eye:f.eye,look:[-.6,-.5],mouth:nudges>2?'grin':'flat',ember:.5+.5*Math.sin(clock*1.7)})}});
  b.onclick=()=>{if(gone)return;nudges++;t=0;f.sv-=2;play('boing',.3,1.4+nudges*.15)};
}

for(const a of acts)resized.observe(a.el);
// The letters change size when the font arrives, and everything stands where the letters are.
if(doc.fonts&&doc.fonts.ready)doc.fonts.ready.then(()=>{for(const a of acts){a.stale=true;if(a.seen)refit(a)}wake();if(location.hash&&!root.dataset.moved){const e=$(location.hash.slice(1));if(e)e.scrollIntoView({behavior:'auto'})}});
for(const n of['wheel','touchstart','keydown'])addEventListener(n,()=>{root.dataset.moved=1},{passive:true,once:true});
window.Fizz={acts,get total(){return total}};   // for tools/site.test.mjs

})();
