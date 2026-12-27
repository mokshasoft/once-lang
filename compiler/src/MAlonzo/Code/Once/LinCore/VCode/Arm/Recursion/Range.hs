{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Prim
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.Meaning
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Arm.Recursion.Range._.Sig
d_Sig_18 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Recursion.Range._.Sig.info
d_info_26 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_26 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Range._.Sig.sA
d_sA_28 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_28 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Range._.Sig.sB
d_sB_30 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_30 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Range._.opF
d_opF_34 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_opF_34 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Core.Meaning.d_opF_798 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Range.W._%ˢ_
d__'37''738'__44 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d__'37''738'__44 v0 ~v1 = du__'37''738'__44 v0
du__'37''738'__44 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer
du__'37''738'__44 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d__'37''738'__122
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W._/ˢ_
d__'47''738'__46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d__'47''738'__46 v0 ~v1 = du__'47''738'__46 v0
du__'47''738'__46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer
du__'47''738'__46 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d__'47''738'__116
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W._<ˢ_
d__'60''738'__48 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Bool
d__'60''738'__48 v0 ~v1 = du__'60''738'__48 v0
du__'60''738'__48 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Bool
du__'60''738'__48 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d__'60''738'__76
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W._divℕ_
d__divℕ__50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d__divℕ__50 ~v0 ~v1 = du__divℕ__50
du__divℕ__50 :: Integer -> Integer -> Integer
du__divℕ__50 = coe MAlonzo.Code.Once.Spec.Word.du__divℕ__88
-- Once.LinCore.VCode.Arm.Recursion.Range.W._modℕ_
d__modℕ__52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d__modℕ__52 ~v0 ~v1 = du__modℕ__52
du__modℕ__52 :: Integer -> Integer -> Integer
du__modℕ__52 = coe MAlonzo.Code.Once.Spec.Word.du__modℕ__90
-- Once.LinCore.VCode.Arm.Recursion.Range.W._≡ʷ_
d__'8801''695'__54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Bool
d__'8801''695'__54 ~v0 ~v1 = du__'8801''695'__54
du__'8801''695'__54 :: Integer -> Integer -> Bool
du__'8801''695'__54
  = coe MAlonzo.Code.Once.Spec.Word.du__'8801''695'__82
-- Once.LinCore.VCode.Arm.Recursion.Range.W._⊕_
d__'8853'__56 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d__'8853'__56 v0 ~v1 = du__'8853'__56 v0
du__'8853'__56 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer
du__'8853'__56 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d__'8853'__28
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W._⊖_
d__'8854'__58 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d__'8854'__58 v0 ~v1 = du__'8854'__58 v0
du__'8854'__58 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer
du__'8854'__58 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d__'8854'__34
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W._⊗_
d__'8855'__60 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d__'8855'__60 v0 ~v1 = du__'8855'__60 v0
du__'8855'__60 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer
du__'8855'__60 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d__'8855'__40
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.InRange
d_InRange_62 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> ()
d_InRange_62 = erased
-- Once.LinCore.VCode.Arm.Recursion.Range.W.Word
d_Word_64 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  ()
d_Word_64 = erased
-- Once.LinCore.VCode.Arm.Recursion.Range.W.fromℤ
d_fromℤ_66 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer
d_fromℤ_66 v0 ~v1 = du_fromℤ_66 v0
du_fromℤ_66 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Integer
du_fromℤ_66 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.half
d_half_68 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer
d_half_68 v0 ~v1 = du_half_68 v0
du_half_68 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
du_half_68 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_half_50
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.inRange?
d_inRange'63'_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_inRange'63'_70 v0 ~v1 = du_inRange'63'_70 v0
du_inRange'63'_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_inRange'63'_70 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_inRange'63'_66
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.intMin
d_intMin_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer
d_intMin_72 v0 ~v1 = du_intMin_72 v0
du_intMin_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
du_intMin_72 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_intMin_56
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.modulus
d_modulus_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer
d_modulus_74 v0 ~v1 = du_modulus_74 v0
du_modulus_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
du_modulus_74 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_modulus_12
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.modulus≢0
d_modulus'8802'0_76 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Data.Nat.Base.T_NonZero_112
d_modulus'8802'0_76 v0 ~v1 = du_modulus'8802'0_76 v0
du_modulus'8802'0_76 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Data.Nat.Base.T_NonZero_112
du_modulus'8802'0_76 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_modulus'8802'0_14
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.negOne
d_negOne_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer
d_negOne_78 v0 ~v1 = du_negOne_78 v0
du_negOne_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
du_negOne_78 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_negOne_58
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.norm
d_norm_80 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer
d_norm_80 v0 ~v1 = du_norm_80 v0
du_norm_80 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Integer
du_norm_80 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_norm_18
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.tdivℤ
d_tdivℤ_82 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d_tdivℤ_82 ~v0 ~v1 = du_tdivℤ_82
du_tdivℤ_82 :: Integer -> Integer -> Integer
du_tdivℤ_82 = coe MAlonzo.Code.Once.Spec.Word.du_tdivℤ_104
-- Once.LinCore.VCode.Arm.Recursion.Range.W.tmodℤ
d_tmodℤ_84 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer -> Integer
d_tmodℤ_84 ~v0 ~v1 = du_tmodℤ_84
du_tmodℤ_84 :: Integer -> Integer -> Integer
du_tmodℤ_84 = coe MAlonzo.Code.Once.Spec.Word.du_tmodℤ_106
-- Once.LinCore.VCode.Arm.Recursion.Range.W.toWord
d_toWord_86 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_toWord_86 v0 ~v1 = du_toWord_86 v0
du_toWord_86 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_toWord_86 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Spec.Word.du_toWord_72
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0)) v1
-- Once.LinCore.VCode.Arm.Recursion.Range.W.toℤ
d_toℤ_88 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer
d_toℤ_88 v0 ~v1 = du_toℤ_88 v0
du_toℤ_88 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Integer
du_toℤ_88 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_toℤ_52
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.W.⊝_
d_'8861'__90 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> Integer
d_'8861'__90 v0 ~v1 = du_'8861'__90 v0
du_'8861'__90 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Integer
du_'8861'__90 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_'8861'__46
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.InR
d_InR_92 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Integer -> ()
d_InR_92 = erased
-- Once.LinCore.VCode.Arm.Recursion.Range.Op2
d_Op2_96 a0 a1 = ()
data T_Op2_96
  = C_o'45'add_98 | C_o'45'sub_100 | C_o'45'mul_102 | C_o'45'mod_104
-- Once.LinCore.VCode.Arm.Recursion.Range.ir2
d_ir2_108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  T_Op2_96 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10
d_ir2_108 ~v0 ~v1 ~v2 v3 = du_ir2_108 v3
du_ir2_108 ::
  T_Op2_96 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10
du_ir2_108 v0
  = case coe v0 of
      C_o'45'add_98 -> coe MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24
      C_o'45'sub_100 -> coe MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28
      C_o'45'mul_102 -> coe MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32
      C_o'45'mod_104 -> coe MAlonzo.Code.Once.Arith.Machine.IR.C_amod_38
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Range.w2
d_w2_110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  T_Op2_96 -> Integer -> Integer -> Integer
d_w2_110 v0 ~v1 v2 v3 v4 = du_w2_110 v0 v2 v3 v4
du_w2_110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Op2_96 -> Integer -> Integer -> Integer
du_w2_110 v0 v1 v2 v3
  = case coe v1 of
      C_o'45'add_98
        -> coe
             MAlonzo.Code.Once.Spec.Word.d__'8853'__28
             (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
             (coe v2) (coe v3)
      C_o'45'sub_100
        -> coe
             MAlonzo.Code.Once.Spec.Word.d__'8854'__34
             (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
             (coe v2) (coe v3)
      C_o'45'mul_102
        -> coe
             MAlonzo.Code.Once.Spec.Word.d__'8855'__40
             (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
             (coe v2) (coe v3)
      C_o'45'mod_104
        -> coe
             MAlonzo.Code.Once.Spec.Word.d__'37''738'__122
             (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
             (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Range.II
d_II_128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_II_128 ~v0 ~v1 = du_II_128
du_II_128 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8
du_II_128
  = coe
      MAlonzo.Code.Once.Arith.Machine.IR.d_shape'45'as'45'type_50
      (coe
         MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16
         (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12)
         (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12))
-- Once.LinCore.VCode.Arm.Recursion.Range.IsBin
d_IsBin_134 a0 a1 a2 a3 a4 = ()
data T_IsBin_134
  = C_bin'45'01_138 T_Op2_96 | C_bin'45'10_142 T_Op2_96
-- Once.LinCore.VCode.Arm.Recursion.Range.binView
d_binView_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_IsBin_134
d_binView_150 ~v0 ~v1 ~v2 ~v3 v4 = du_binView_150 v4
du_binView_150 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_IsBin_134
du_binView_150 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> case coe v4 of
                       MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v8 v9
                         -> case coe v8 of
                              MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v11
                                -> case coe v11 of
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'01_138
                                                                                  (coe
                                                                                     C_o'45'add_98))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'10_142
                                                                                  (coe
                                                                                     C_o'45'add_98))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v8 v9
                         -> case coe v8 of
                              MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v11
                                -> case coe v11 of
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'01_138
                                                                                  (coe
                                                                                     C_o'45'sub_100))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'10_142
                                                                                  (coe
                                                                                     C_o'45'sub_100))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32 v8 v9
                         -> case coe v8 of
                              MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v11
                                -> case coe v11 of
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'01_138
                                                                                  (coe
                                                                                     C_o'45'mul_102))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'10_142
                                                                                  (coe
                                                                                     C_o'45'mul_102))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       MAlonzo.Code.Once.Arith.Machine.IR.C_amod_38 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v10
                                -> case coe v10 of
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v14
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v15 v16
                                              -> case coe v14 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v8 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v18
                                                            -> case coe v18 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v22
                                                                   -> case coe v22 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'01_138
                                                                                  (coe
                                                                                     C_o'45'mod_104))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v14
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v15 v16
                                              -> case coe v14 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v8 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v18
                                                            -> case coe v18 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v22
                                                                   -> case coe v22 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               (coe
                                                                                  C_bin'45'10_142
                                                                                  (coe
                                                                                     C_o'45'mod_104))
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Range.binS
d_binS_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_binS_152 ~v0 ~v1 v2 = du_binS_152 v2
du_binS_152 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_binS_152 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
      (coe
         du_binView_150
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_sem_118
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
-- Once.LinCore.VCode.Arm.Recursion.Range.IsCmp
d_IsCmp_160 a0 a1 a2 a3 a4 = ()
data T_IsCmp_160 = C_is'45'cmp_164
-- Once.LinCore.VCode.Arm.Recursion.Range.cmpView
d_cmpView_172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_IsCmp_160
d_cmpView_172 ~v0 ~v1 ~v2 ~v3 v4 = du_cmpView_172 v4
du_cmpView_172 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_IsCmp_160
du_cmpView_172 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_primV_96 v2
           -> case coe v2 of
                MAlonzo.Code.Once.Arith.Prim.C_p'45'cmp_258 v3
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_is'45'cmp_164)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Range.cmpS
d_cmpS_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_cmpS_176 ~v0 ~v1 v2 = du_cmpS_176 v2
du_cmpS_176 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_cmpS_176 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
      (coe
         du_cmpView_172
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_sem_118
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
-- Once.LinCore.VCode.Arm.Recursion.Range.rngS
d_rngS_180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_rngS_180 ~v0 ~v1 v2 = du_rngS_180 v2
du_rngS_180 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_rngS_180 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe du_binS_152 (coe v0)) (coe du_cmpS_176 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Range.binW
d_binW_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  T_IsBin_134 -> Integer -> Integer -> Integer
d_binW_190 v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_binW_190 v0 v5 v6 v7
du_binW_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_IsBin_134 -> Integer -> Integer -> Integer
du_binW_190 v0 v1 v2 v3
  = case coe v1 of
      C_bin'45'01_138 v4
        -> coe du_w2_110 (coe v0) (coe v4) (coe v2) (coe v3)
      C_bin'45'10_142 v4
        -> coe du_w2_110 (coe v0) (coe v4) (coe v3) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Range.bin-ret
d_bin'45'ret_214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  T_IsBin_134 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bin'45'ret_214 = erased
-- Once.LinCore.VCode.Arm.Recursion.Range.if-inR
d_if'45'inR_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_if'45'inR_270 = erased
-- Once.LinCore.VCode.Arm.Recursion.Range.zero-inR
d_zero'45'inR_280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zero'45'inR_280 = erased
-- Once.LinCore.VCode.Arm.Recursion.Range.w2-range
d_w2'45'range_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  T_Op2_96 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w2'45'range_288 = erased
-- Once.LinCore.VCode.Arm.Recursion.Range.binW-range
d_binW'45'range_320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  T_IsBin_134 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_binW'45'range_320 = erased
