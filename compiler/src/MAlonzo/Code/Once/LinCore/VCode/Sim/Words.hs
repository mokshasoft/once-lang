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

module MAlonzo.Code.Once.LinCore.VCode.Sim.Words where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.Words
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Sim.Words._.Coalg
d_Coalg_44 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_Coalg_44 ~v0 ~v1 ~v2 = du_Coalg_44
du_Coalg_44 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_Coalg_44
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1674
-- Once.LinCore.VCode.Sim.Words._.Defs
d_Defs_50 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Words._.LF
d_LF_76 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Words._.LF∙
d_LF'8729'_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_78 ~v0 ~v1 ~v2 = du_LF'8729'_78
du_LF'8729'_78 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_78
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Sim.Words._.LTy
d_LTy_82 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Words._.Id
d_Id_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Id_786 = erased
-- Once.LinCore.VCode.Sim.Words._.Lam
d_Lam_788 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.VCode.Sim.Words._.MV
d_MV_790 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Words._.hdr
d_hdr_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer
d_hdr_824 ~v0 ~v1 ~v2 = du_hdr_824
du_hdr_824 :: Integer
du_hdr_824 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_hdr_854
-- Once.LinCore.VCode.Sim.Words._.wsz
d_wsz_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_882 ~v0 ~v1 ~v2 = du_wsz_882
du_wsz_882 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_882 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Sim.Words._.Univ
d_Univ_976 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Words._.cty
d_cty_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_1006 ~v0 ~v1 ~v2 = du_cty_1006
du_cty_1006 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_1006
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3074
-- Once.LinCore.VCode.Sim.Words._.Univ.cts
d_cts_1418 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_1418 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3132 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.cts⊆
d_cts'8838'_1420 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_1420 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3136 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.keys
d_keys_1422 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_1422 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3122 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.lct
d_lct_1424 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_1424 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3142 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.nus
d_nus_1426 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_1426 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3126 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.obs
d_obs_1428 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_1428 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3128 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.ops
d_ops_1430 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_1430 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3130 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.tys
d_tys_1432 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_1432 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3124 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.Univ.tys-cl
d_tys'45'cl_1434 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_1434 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3140 (coe v0)
-- Once.LinCore.VCode.Sim.Words._.okey
d_okey_1440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_okey_1440 v0 ~v1 ~v2 = du_okey_1440 v0
du_okey_1440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_okey_1440 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.du_okey_1210 (coe v0) v2 v3
      v4 v5 v6
-- Once.LinCore.VCode.Sim.Words._.Rel.At
d_At_1456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] -> ()
d_At_1456 = erased
-- Once.LinCore.VCode.Sim.Words._.Rel.CodeOf
d_CodeOf_1458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_CodeOf_1458 = erased
-- Once.LinCore.VCode.Sim.Words._.Rel.CodeOfC
d_CodeOfC_1460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_CodeOfC_1460 = erased
-- Once.LinCore.VCode.Sim.Words._.Rel.CodeOfF
d_CodeOfF_1462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_CodeOfF_1462 = erased
-- Once.LinCore.VCode.Sim.Words._.Rel.W
d_W_1468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  ()
d_W_1468 = erased
-- Once.LinCore.VCode.Sim.Words._.Rel.Word1
d_Word1_1470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_Word1_1470 = erased
-- Once.LinCore.VCode.Sim.Words._.Rel.cellPtr
d_cellPtr_1474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_cellPtr_1474 ~v0 ~v1 ~v2 = du_cellPtr_1474
du_cellPtr_1474 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_cellPtr_1474 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Words.du_cellPtr_2616 v3
-- Once.LinCore.VCode.Sim.Words._.muLay
d_muLay_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2550
d_muLay_1524 ~v0 ~v1 ~v2 = du_muLay_1524
du_muLay_1524 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2550
du_muLay_1524
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2558
-- Once.LinCore.VCode.Sim.Words.lastW
d_lastW_1528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () -> AgdaAny -> [AgdaAny] -> AgdaAny
d_lastW_1528 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_lastW_1528 v4 v5
du_lastW_1528 :: AgdaAny -> [AgdaAny] -> AgdaAny
du_lastW_1528 v0 v1
  = case coe v1 of
      [] -> coe v0
      (:) v2 v3 -> coe du_lastW_1528 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Words.initW
d_initW_1540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () -> AgdaAny -> [AgdaAny] -> [AgdaAny]
d_initW_1540 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_initW_1540 v4 v5
du_initW_1540 :: AgdaAny -> [AgdaAny] -> [AgdaAny]
du_initW_1540 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
             (coe du_initW_1540 (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Words.ordW
d_ordW_1552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () -> [AgdaAny] -> [AgdaAny]
d_ordW_1552 ~v0 ~v1 ~v2 ~v3 v4 = du_ordW_1552 v4
du_ordW_1552 :: [AgdaAny] -> [AgdaAny]
du_ordW_1552 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe du_lastW_1528 (coe v1) (coe v2))
             (coe du_initW_1540 (coe v1) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Words.VRelW._.At
d_At_1570 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] -> ()
d_At_1570 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW._.CodeOf
d_CodeOf_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_CodeOf_1572 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW._.CodeOfC
d_CodeOfC_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_CodeOfC_1574 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW._.CodeOfF
d_CodeOfF_1576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_CodeOfF_1576 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW._.W
d_W_1578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  ()
d_W_1578 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW._.Word1
d_Word1_1580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_Word1_1580 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW._.cellPtr
d_cellPtr_1584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_cellPtr_1584 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_cellPtr_1584
du_cellPtr_1584 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_cellPtr_1584
  = coe MAlonzo.Code.Once.LinCore.Words.du_cellPtr_2616
-- Once.LinCore.VCode.Sim.Words.VRelW.Rd
d_Rd_1586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  ()
d_Rd_1586 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW.θR
d_θR_1588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_θR_1588 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_θR_1588 v6
du_θR_1588 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_θR_1588 v0
  = coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v0)
-- Once.LinCore.VCode.Sim.Words.VRelW.hpR
d_hpR_1590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_hpR_1590 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_hpR_1590 v6
du_hpR_1590 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_hpR_1590 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0))
-- Once.LinCore.VCode.Sim.Words.VRelW.alR
d_alR_1594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
d_alR_1594 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_alR_1594 v6
du_alR_1594 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
du_alR_1594 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0))
-- Once.LinCore.VCode.Sim.Words.VRelW.LiveB
d_LiveB_1598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer -> Integer -> ()
d_LiveB_1598 = erased
-- Once.LinCore.VCode.Sim.Words.VRelW.place
d_place_1606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_place_1606 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_place_1606 v6 v7
du_place_1606 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_place_1606 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
      (coe v0 v1)
-- Once.LinCore.VCode.Sim.Words.VRelW.VV
d_VV_1616 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
data T_VV_1616
  = C_vone_1620 |
    C_vpair_1634 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
                 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] T_VV_1616
                 T_VV_1616 |
    C_vinl_1646 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
                [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] T_VV_1616 |
    C_vinr_1658 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
                [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] T_VV_1616 |
    C_vbase_1664 |
    C_vmuC_1674 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
                T_VV_1616 AgdaAny MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_vnil_1680 |
    C_vcons_1690 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
                 T_VV_1616 AgdaAny MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_vct_1700 T_VV_1616 |
    C_vfn_1728 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 AgdaAny
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 T_VV_1616
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_vnu_1748 [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
               MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 T_VV_1616
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
-- Once.LinCore.VCode.Sim.Words.VRelW.vv-len
d_vv'45'len_1758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VV_1616 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_vv'45'len_1758 = erased
-- Once.LinCore.VCode.Sim.Words._.Key
d_Key_6205 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Words._.MuLay
d_MuLay_6673 a0 a1 a2 = ()
