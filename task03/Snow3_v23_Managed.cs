// CodeRun Snow #3 | Count integers divisible by their largest digit.
// One exact signed rank difference per base, one common denominator.
// C#/.NET 8. No unsafe mode, generated native code or extra files.
using System;
using System.Runtime.CompilerServices;

static class Program
{
    static void Main()
    {
        var input=Console.OpenStandardInput();
        byte[] raw = new byte[4096];
        int size = 0;
        while (true)
        {
            if (size == raw.Length) Array.Resize(ref raw, size * 2);
            int n = input.Read(raw,size,raw.Length-size);
            if (n == 0) break;
            size += n;
        }
        byte[] output = new byte[1040];
        int i = Solve(raw,size,output);
        Console.OpenStandardOutput().Write(output,i,output.Length-i);
    }

    // Number of j in [0,a) such that (prefix * 10 + j) mod m = 0.
    static int Count(int x, int a, int m) => (x+a+m-1)/m - (x+m-1)/m;

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static int Solve(byte[] raw, int size, byte[] output)
    {
        // Align L and R+1 by the units digit. Positions run from n down to 1.
        const int W = 1004;
        byte[] digits = new byte[2*W];
        int n = 3, at = 0;
        for (int k = 0; k <= W; k += W)
        {
            while (at < size && raw[at] <= 32) ++at;
            int first = at;
            while (at < size && raw[at] > 32) ++at;
            int len = at-first;
            if (len >= n) n = len+1;
            for (int i = 1; i <= len; ++i) digits[k+i] = (byte)(raw[at-i]-48);
        }
        for (int i = W+1; ++digits[i] == 10; ++i) digits[i] = 0;

        int sharedMax=0, top=n;
        while (top>0 && digits[top]==digits[W+top])
        {
            sharedMax=Math.Max(sharedMax,(int)digits[top]);
            --top;
        }
        long[] sum = new long[108];
        ulong[] rank = new ulong[54];
        int[] diff = new int[W];
        int used = 1;
        // Under a digit cap d, compare counts divisible by d vs d+1.
        // Each full set of last digits 0..d-1 cancels against the second count;
        // the extra digit d leaves divisibility by d/gcd(10,d) on the prefix.
        // For d=4,8 repeat this recurrence to remove the remaining factors of 2.
        // Resulting coefficients: 3 and 23 (5 + 2*9), plus short tail terms.
        // Cap 9 has no upper digit restriction: just ceil(bound / 9).
        for (int d = Math.Max(1,sharedMax); d <= 9; ++d)
        {
            int b = d+1;
            int k = d == 9 ? 0 : d == 8 ? 3 : d == 4 ? 2 : 1;
            int q = d == 9 ? 9 : d == 7 ? 7 : d % 3 == 0 ? 3 : 1;
            int scale = 63/q;
            for (int side = 0; side <= W; side += W)
            {
                int sign = side == 0 ? -1 : 1;
                int prefix = 0, corr = 0;
                for (int i = n; i != 0; --i)
                {
                    int z = digits[side+i], a = z < b ? z : b;
                    int x = 10*prefix;
                    if (i > k)
                    {
                        diff[i] += sign*a;
                        // For q coprime to 10 the excess over rank/q is
                        // additive. For 3 and 9 it telescopes to a ceiling.
                        if (q == 7) corr += 7*Count(x,a,7)-a;
                    }
                    else
                    {
                        int t = Count(x,a,d>>(i-1));
                        if (i == 1) t -= Count(x,a,b);
                        if (i == 3) t += 2*a;
                        sum[0] += sign * 63 * t;
                    }
                    prefix = (x+a)%2520;
                    if (i > k && (i == k+1 || z >= b) && (q == 3 || q == 9)) corr = (q-prefix%q)%q;
                    if (z >= b) break;
                }
                sum[0] += sign * scale * corr;
            }

            // Accumulate the signed difference of the two capped ranks,
            // not two separately converted integers. The ranks are monotone,
            // hence each full prefix difference is nonnegative.
            int len = 0;
            long pow = 1, chunk = 0, limit = long.MaxValue/b;
            for (int i = top; i > k; --i)
            {
                chunk = b*chunk + diff[i];
                diff[i] = 0;
                pow *= b;
                if (pow <= limit && i != k+1) continue;
                long c = chunk;
                for (int j = 0; j < len; ++j)
                {
                    ulong hi = Math.BigMul(rank[j],(ulong)pow,out ulong lo);
                    ulong r = lo + (ulong)c;
                    c = (long)hi + (c>>63) + (r<lo ? 1 : 0);
                    rank[j] = r;
                }
                if (c != 0) rank[len++] = (ulong)c;
                chunk = 0; pow = 1;
            }
            int factor = scale * (d == 4 ? 3 : d == 8 ? 23 : 1);
            used = Math.Max(used,2*len);
            for (int i=0; i<len; ++i)
            {
                sum[2*i] += (long)factor*(uint)rank[i];
                sum[2*i+1] += (long)factor*(uint)(rank[i]>>32);
            }
        }
        long carry=0;
        for (int i=0; i<used; ++i)
        {
            long x=sum[i]+carry;
            sum[i]=(uint)x; carry=x>>32;
        }
        if (carry != 0) sum[used++]=carry;
        long rem=0;
        for (int i=used-1; i>=0; --i)
        {
            long x=(rem<<32)+sum[i];
            sum[i]=x/63;
            rem=x-63*sum[i];
        }
        int pos=output.Length;
        output[--pos]=10;
        do
        {
            while (used>0 && sum[used-1]==0) --used;
            ulong r=0;
            for (int i=used-1; i>=0; --i)
            {
                ulong x=(r<<32)+(uint)sum[i];
                ulong q=x/1000000000;
                sum[i]=(long)q;
                r=x-q*1000000000;
            }
            uint digits9=(uint)r;
            for(int j=0;j<9;++j)
            {
                output[--pos]=(byte)(48+digits9%10);
                digits9/=10;
            }
        } while (used>0 && (used>1 || sum[0]!=0));
        while (pos<output.Length-2 && output[pos]==48) ++pos;
        return pos;
    }
}
