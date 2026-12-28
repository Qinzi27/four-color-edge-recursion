// Exercise the exact decoding and checking functions embedded in the viewer.
// Run with node formal/wide/view-test.mjs. No browser or external package needed.
import { readFileSync } from 'node:fs'
import { gunzipSync } from 'node:zlib'
import { runInNewContext } from 'node:vm'
import assert from 'node:assert/strict'

const html=readFileSync(new URL('../../docs/WideProof.html', import.meta.url),'utf8')
const payload=html.split('id="payload">')[1].split('</script>')[0]
const db=JSON.parse(gunzipSync(Buffer.from(payload,'base64')))
const script=html.split('<script>')[1].split('</script>')[0]
const ctx={}
runInNewContext(script.split('init().catch')[0],ctx,{timeout:2000})
let stepsSeen=0, releasesSeen=0
assert.equal(Object.keys(db.trace).length,45)
assert.equal(Object.keys(db.releases).length,64)
assert.ok(db.trace['three18/returnA'] && db.releases['three18/middle/1/1'])
for(const [task,steps] of Object.values(db.trace)){
  const n=task.rows[0].length
  const expected=new Set()
  if(task.target) {
    for(const [x,c] of [...task.target].entries()){
      if(c!=='.')expected.add(4*(task.row*n+x)+Number(c))
    }
  }else expected.add(0)
  for(const [i,s] of steps.entries()){
    const r=ctx.reason(steps,i,n)
    assert.equal(s[0],r.v)
    for(const v of r.clause){
      const {p,c}=ctx.literal(v,n)
      assert.equal(4*p+c,Math.abs(v))
      assert.ok(p>=0 && p<task.rows.length*n && 1<=c && c<=4)
    }
    expected.delete(r.v)
    stepsSeen++
  }
  assert.equal(expected.size,0)
  const i=steps.findIndex(s=>s[2].length)
  const old=steps[i][2][0]
  steps[i][2][0]=i
  assert.throws(()=>ctx.reason(steps,i,n))
  steps[i][2][0]=old
}
for(const [rows,loops,fills] of Object.values(db.releases)){
  for(const [k,sol] of Object.entries(fills)){
    assert.equal(ctx.checkFill(rows,loops,+k,sol),true)
    const broken=sol.slice()
    broken[0]='2'+broken[0].slice(1)
    assert.throws(()=>ctx.checkFill(rows,loops,+k,broken))
    releasesSeen++
  }
}
assert.equal(stepsSeen,26801)
assert.equal(releasesSeen,4559)
console.log({stepsSeen,releasesSeen,negativeControls:45+releasesSeen})
