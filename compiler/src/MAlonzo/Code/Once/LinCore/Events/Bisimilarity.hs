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

module MAlonzo.Code.Once.LinCore.Events.Bisimilarity where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Data.Sum.Relation.Binary.Pointwise
import qualified MAlonzo.Code.Once.IR.Semantics.Iterative
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Meaning
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Events.Bisimilarity._.Env
d_Env_48 a0 a1 a2 = ()
-- Once.LinCore.Events.Bisimilarity._.LTy
d_LTy_78 a0 a1 = ()
-- Once.LinCore.Events.Bisimilarity._.Own
d_Own_98 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Events.Bisimilarity._.Tm
d_Tm_108 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Events.Bisimilarity._.bindT
d_bindT_132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_bindT_132 ~v0 ~v1 = du_bindT_132
du_bindT_132 ::
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_bindT_132 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78 v2 v3
-- Once.LinCore.Events.Bisimilarity._.block
d_block_136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_block_136 ~v0 ~v1 = du_block_136
du_block_136 ::
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_block_136 v0 v1
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 v1
-- Once.LinCore.Events.Bisimilarity._.emb
d_emb_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_emb_164 ~v0 ~v1 = du_emb_164
du_emb_164 ::
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_emb_164 v0 v1
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_emb_132 v1
-- Once.LinCore.Events.Bisimilarity._.embB
d_embB_166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_embB_166 ~v0 ~v1 = du_embB_166
du_embB_166 ::
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_embB_166 v0 v1
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_embB_114 v1
-- Once.LinCore.Events.Bisimilarity._.ownT
d_ownT_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ownT_400 ~v0 ~v1 = du_ownT_400
du_ownT_400 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ownT_400 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248 v1 v2 v3 v4 v5
-- Once.LinCore.Events.Bisimilarity._.ownω
d_ownω_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ownω_404 v0 ~v1 = du_ownω_404 v0
du_ownω_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ownω_404 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownω_2482 (coe v0)
-- Once.LinCore.Events.Bisimilarity._.⟦_⟧
d_'10214'_'10215'_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_'10214'_'10215'_448 = erased
-- Once.LinCore.Events.Bisimilarity._.Sem.Lᶜ
d_L'7580'_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_L'7580'_810 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
      (coe v1)
-- Once.LinCore.Events.Bisimilarity._≈_
d__'8776'__834 a0 a1 a2 a3 a4 = ()
data T__'8776'__834 = C_constructor_850 T_Bl_838
-- Once.LinCore.Events.Bisimilarity.Bl
d_Bl_838 a0 a1 a2 a3 a4 = ()
data T_Bl_838
  = C_'8776'ret_856 | C_'8776'step_862 T__'8776'__834 |
    C_'8776'call_874 (AgdaAny -> T_Bl_838) | C_'8776'halt_880
-- Once.LinCore.Events.Bisimilarity._≈_.block≈
d_block'8776'_848 :: T__'8776'__834 -> T_Bl_838
d_block'8776'_848 v0
  = case coe v0 of
      C_constructor_850 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈-refl
d_'8776''45'refl_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834
d_'8776''45'refl_886 v0 v1 ~v2 v3 = du_'8776''45'refl_886 v0 v1 v3
du_'8776''45'refl_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834
du_'8776''45'refl_886 v0 v1 v2
  = coe
      C_constructor_850
      (coe
         du_Bl'45'refl_892 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2)))
-- Once.LinCore.Events.Bisimilarity.Bl-refl
d_Bl'45'refl_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 -> T_Bl_838
d_Bl'45'refl_892 v0 v1 ~v2 v3 = du_Bl'45'refl_892 v0 v1 v3
du_Bl'45'refl_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 -> T_Bl_838
du_Bl'45'refl_892 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v3
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe C_'8776'ret_856
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    C_'8776'step_862
                    (coe du_'8776''45'refl_886 (coe v0) (coe v1) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v3 v4 v5
        -> coe
             C_'8776'call_874
             (\ v6 -> coe du_Bl'45'refl_892 (coe v0) (coe v1) (coe v5 v6))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v3 v4
        -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈-sym
d_'8776''45'sym_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834 -> T__'8776'__834
d_'8776''45'sym_918 v0 v1 ~v2 v3 v4 v5
  = du_'8776''45'sym_918 v0 v1 v3 v4 v5
du_'8776''45'sym_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834 -> T__'8776'__834
du_'8776''45'sym_918 v0 v1 v2 v3 v4
  = coe
      C_constructor_850
      (coe
         du_Bl'45'sym_926 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe d_block'8776'_848 (coe v4)))
-- Once.LinCore.Events.Bisimilarity.Bl-sym
d_Bl'45'sym_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_Bl_838 -> T_Bl_838
d_Bl'45'sym_926 v0 v1 ~v2 v3 v4 v5
  = du_Bl'45'sym_926 v0 v1 v3 v4 v5
du_Bl'45'sym_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_Bl_838 -> T_Bl_838
du_Bl'45'sym_926 v0 v1 v2 v3 v4
  = case coe v4 of
      C_'8776'ret_856 -> coe C_'8776'ret_856
      C_'8776'step_862 v7
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v8
               -> case coe v8 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v10
                             -> case coe v10 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
                                    -> coe
                                         C_'8776'step_862
                                         (coe
                                            du_'8776''45'sym_918 (coe v0) (coe v1) (coe v9)
                                            (coe v11) (coe v7))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'call_874 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v10 v11 v12
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v13 v14 v15
                      -> coe
                           C_'8776'call_874
                           (\ v16 ->
                              coe
                                du_Bl'45'sym_926 (coe v0) (coe v1) (coe v12 v16) (coe v15 v16)
                                (coe v9 v16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'halt_880 -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈-trans
d_'8776''45'trans_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834 -> T__'8776'__834 -> T__'8776'__834
d_'8776''45'trans_944 v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_'8776''45'trans_944 v0 v1 v3 v4 v5 v6 v7
du_'8776''45'trans_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834 -> T__'8776'__834 -> T__'8776'__834
du_'8776''45'trans_944 v0 v1 v2 v3 v4 v5 v6
  = coe
      C_constructor_850
      (coe
         du_Bl'45'trans_954 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v4))
         (coe d_block'8776'_848 (coe v5)) (coe d_block'8776'_848 (coe v6)))
-- Once.LinCore.Events.Bisimilarity.Bl-trans
d_Bl'45'trans_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_Bl_838 -> T_Bl_838 -> T_Bl_838
d_Bl'45'trans_954 v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_Bl'45'trans_954 v0 v1 v3 v4 v5 v6 v7
du_Bl'45'trans_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_Bl_838 -> T_Bl_838 -> T_Bl_838
du_Bl'45'trans_954 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'8776'ret_856 -> coe seq (coe v6) (coe C_'8776'ret_856)
      C_'8776'step_862 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v10
               -> case coe v10 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v12
                             -> case coe v12 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v13
                                    -> case coe v6 of
                                         C_'8776'step_862 v16
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v17
                                                  -> case coe v17 of
                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v18
                                                         -> coe
                                                              C_'8776'step_862
                                                              (coe
                                                                 du_'8776''45'trans_944 (coe v0)
                                                                 (coe v1) (coe v11) (coe v13)
                                                                 (coe v18) (coe v9) (coe v16))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'call_874 v11
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v12 v13 v14
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v15 v16 v17
                      -> case coe v6 of
                           C_'8776'call_874 v22
                             -> case coe v4 of
                                  MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v23 v24 v25
                                    -> coe
                                         C_'8776'call_874
                                         (\ v26 ->
                                            coe
                                              du_Bl'45'trans_954 (coe v0) (coe v1) (coe v14 v26)
                                              (coe v17 v26) (coe v25 v26) (coe v11 v26)
                                              (coe v22 v26))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'halt_880 -> coe seq (coe v6) (coe C_'8776'halt_880)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈-blk
d_'8776''45'blk_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8776'__834 -> T__'8776'__834
d_'8776''45'blk_978 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_'8776''45'blk_978 v7
du_'8776''45'blk_978 :: T__'8776'__834 -> T__'8776'__834
du_'8776''45'blk_978 v0
  = coe C_constructor_850 (coe d_block'8776'_848 (coe v0))
-- Once.LinCore.Events.Bisimilarity.>>=-cong
d_'62''62''61''45'cong_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776'__834 -> (AgdaAny -> T__'8776'__834) -> T__'8776'__834
d_'62''62''61''45'cong_1002 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9
  = du_'62''62''61''45'cong_1002 v0 v1 v4 v5 v6 v7 v8 v9
du_'62''62''61''45'cong_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776'__834 -> (AgdaAny -> T__'8776'__834) -> T__'8776'__834
du_'62''62''61''45'cong_1002 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_constructor_850
      (coe
         du_bind'45'Bl_1018 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe v4) (coe v5) (coe d_block'8776'_848 (coe v6)) (coe v7))
-- Once.LinCore.Events.Bisimilarity.bind-Bl
d_bind'45'Bl_1018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T_Bl_838 -> (AgdaAny -> T__'8776'__834) -> T_Bl_838
d_bind'45'Bl_1018 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9
  = du_bind'45'Bl_1018 v0 v1 v4 v5 v6 v7 v8 v9
du_bind'45'Bl_1018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T_Bl_838 -> (AgdaAny -> T__'8776'__834) -> T_Bl_838
du_bind'45'Bl_1018 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_'8776'ret_856
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v9
               -> case coe v9 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v10
                      -> coe d_block'8776'_848 (coe v7 v10)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'step_862 v10
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v11
               -> case coe v11 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v12
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v13
                             -> case coe v13 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v14
                                    -> coe
                                         C_'8776'step_862
                                         (coe
                                            du_'62''62''61''45'cong_1002 (coe v0) (coe v1) (coe v12)
                                            (coe v14) (coe v4) (coe v5) (coe v10) (coe v7))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'call_874 v12
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v13 v14 v15
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v16 v17 v18
                      -> coe
                           C_'8776'call_874
                           (\ v19 ->
                              coe
                                du_bind'45'Bl_1018 (coe v0) (coe v1) (coe v15 v19) (coe v18 v19)
                                (coe v4) (coe v5) (coe v12 v19) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'halt_880 -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.iter-cong
d_iter'45'cong_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> T__'8776'__834) -> T__'8776'__834 -> T__'8776'__834
d_iter'45'cong_1054 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9
  = du_iter'45'cong_1054 v0 v1 v4 v5 v6 v7 v8 v9
du_iter'45'cong_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> T__'8776'__834) -> T__'8776'__834 -> T__'8776'__834
du_iter'45'cong_1054 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_constructor_850
      (coe
         du_iter'45'Bl_1070 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.IR.Semantics.Iterative.d_force_16 (coe v4))
         (coe MAlonzo.Code.Once.IR.Semantics.Iterative.d_force_16 (coe v5))
         (coe v6) (coe d_block'8776'_848 (coe v7)))
-- Once.LinCore.Events.Bisimilarity.iter-Bl
d_iter'45'Bl_1070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> T__'8776'__834) -> T_Bl_838 -> T_Bl_838
d_iter'45'Bl_1070 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9
  = du_iter'45'Bl_1070 v0 v1 v4 v5 v6 v7 v8 v9
du_iter'45'Bl_1070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> T__'8776'__834) -> T_Bl_838 -> T_Bl_838
du_iter'45'Bl_1070 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_'8776'ret_856
        -> case coe v4 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v9
               -> case coe v9 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v10
                      -> case coe v10 of
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v11
                             -> coe C_'8776'ret_856
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
                             -> coe
                                  C_'8776'step_862
                                  (coe
                                     du_iter'45'cong_1054 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v2 v11) (coe v3 v11) (coe v6) (coe v6 v11))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'step_862 v10
        -> case coe v4 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v11
               -> case coe v11 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v12
                      -> case coe v5 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v13
                             -> case coe v13 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v14
                                    -> coe
                                         C_'8776'step_862
                                         (coe
                                            du_iter'45'cong_1054 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v12) (coe v14) (coe v6) (coe v10))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'call_874 v12
        -> case coe v4 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v13 v14 v15
               -> case coe v5 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v16 v17 v18
                      -> coe
                           C_'8776'call_874
                           (\ v19 ->
                              coe
                                du_iter'45'Bl_1070 (coe v0) (coe v1) (coe v2) (coe v3)
                                (coe v15 v19) (coe v18 v19) (coe v6) (coe v12 v19))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'halt_880 -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.pair-drop
d_pair'45'drop_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T__'8776'__834
d_pair'45'drop_1110 v0 v1 ~v2 ~v3 v4 v5 v6 ~v7
  = du_pair'45'drop_1110 v0 v1 v4 v5 v6
du_pair'45'drop_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776'__834
du_pair'45'drop_1110 v0 v1 v2 v3 v4
  = coe
      C_constructor_850
      (coe
         du_pair'45'drop'45'Bl_1126 (coe v0) (coe v1) (coe v3) (coe v4)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2)))
-- Once.LinCore.Events.Bisimilarity.pair-drop-Bl
d_pair'45'drop'45'Bl_1126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 -> T_Bl_838
d_pair'45'drop'45'Bl_1126 v0 v1 ~v2 ~v3 v4 v5 ~v6 v7
  = du_pair'45'drop'45'Bl_1126 v0 v1 v4 v5 v7
du_pair'45'drop'45'Bl_1126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 -> T_Bl_838
du_pair'45'drop'45'Bl_1126 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v5
        -> case coe v5 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe C_'8776'ret_856
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
               -> coe
                    C_'8776'step_862
                    (coe
                       du_pair'45'drop_1110 (coe v0) (coe v1) (coe v6) (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v5 v6 v7
        -> coe
             C_'8776'call_874
             (\ v8 ->
                coe
                  du_pair'45'drop'45'Bl_1126 (coe v0) (coe v1) (coe v2) (coe v3)
                  (coe v7 v8))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v5 v6
        -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.bind-return
d_bind'45'return_1182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834
d_bind'45'return_1182 v0 v1 ~v2 v3
  = du_bind'45'return_1182 v0 v1 v3
du_bind'45'return_1182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834
du_bind'45'return_1182 v0 v1 v2
  = coe
      C_constructor_850
      (coe
         du_bind'45'return'45'Bl_1188 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2)))
-- Once.LinCore.Events.Bisimilarity.bind-return-Bl
d_bind'45'return'45'Bl_1188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 -> T_Bl_838
d_bind'45'return'45'Bl_1188 v0 v1 ~v2 v3
  = du_bind'45'return'45'Bl_1188 v0 v1 v3
du_bind'45'return'45'Bl_1188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 -> T_Bl_838
du_bind'45'return'45'Bl_1188 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v3
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe C_'8776'ret_856
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    C_'8776'step_862
                    (coe du_bind'45'return_1182 (coe v0) (coe v1) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v3 v4 v5
        -> coe
             C_'8776'call_874
             (\ v6 ->
                coe du_bind'45'return'45'Bl_1188 (coe v0) (coe v1) (coe v5 v6))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v3 v4
        -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity._≈[_]_
d__'8776''91'_'93'__1218 a0 a1 a2 a3 a4 a5 a6 = ()
data T__'8776''91'_'93'__1218 = C_constructor_1242 T_BlR_1226
-- Once.LinCore.Events.Bisimilarity.BlR
d_BlR_1226 a0 a1 a2 a3 a4 a5 a6 = ()
data T_BlR_1226
  = C_'8776'retR_1254 AgdaAny |
    C_'8776'stepR_1260 T__'8776''91'_'93'__1218 |
    C_'8776'callR_1272 (AgdaAny -> T_BlR_1226) | C_'8776'haltR_1278
-- Once.LinCore.Events.Bisimilarity._≈[_]_.blockR
d_blockR_1240 :: T__'8776''91'_'93'__1218 -> T_BlR_1226
d_blockR_1240 v0
  = case coe v0 of
      C_constructor_1242 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.ret≈R
d_ret'8776'R_1290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218
d_ret'8776'R_1290 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_ret'8776'R_1290 v7
du_ret'8776'R_1290 :: AgdaAny -> T__'8776''91'_'93'__1218
du_ret'8776'R_1290 v0
  = coe C_constructor_1242 (coe C_'8776'retR_1254 v0)
-- Once.LinCore.Events.Bisimilarity.≈R-blk
d_'8776'R'45'blk_1306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
d_'8776'R'45'blk_1306 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_'8776'R'45'blk_1306 v9
du_'8776'R'45'blk_1306 ::
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
du_'8776'R'45'blk_1306 v0
  = coe C_constructor_1242 (coe d_blockR_1240 (coe v0))
-- Once.LinCore.Events.Bisimilarity.>>=-congR
d_'62''62''61''45'congR_1342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776''91'_'93'__1218 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T__'8776''91'_'93'__1218
d_'62''62''61''45'congR_1342 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
                             v10 v11 v12 v13
  = du_'62''62''61''45'congR_1342 v0 v1 v8 v9 v10 v11 v12 v13
du_'62''62''61''45'congR_1342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776''91'_'93'__1218 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T__'8776''91'_'93'__1218
du_'62''62''61''45'congR_1342 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_constructor_1242
      (coe
         du_bind'45'BlR_1368 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe v4) (coe v5) (coe d_blockR_1240 (coe v6)) (coe v7))
-- Once.LinCore.Events.Bisimilarity.bind-BlR
d_bind'45'BlR_1368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T_BlR_1226 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T_BlR_1226
d_bind'45'BlR_1368 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11 v12
                   v13
  = du_bind'45'BlR_1368 v0 v1 v8 v9 v10 v11 v12 v13
du_bind'45'BlR_1368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T_BlR_1226 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T_BlR_1226
du_bind'45'BlR_1368 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_'8776'retR_1254 v10
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v11
               -> case coe v11 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v12
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v13
                             -> case coe v13 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v14
                                    -> coe d_blockR_1240 (coe v7 v12 v14 v10)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'stepR_1260 v10
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v11
               -> case coe v11 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v12
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v13
                             -> case coe v13 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v14
                                    -> coe
                                         C_'8776'stepR_1260
                                         (coe
                                            du_'62''62''61''45'congR_1342 (coe v0) (coe v1)
                                            (coe v12) (coe v14) (coe v4) (coe v5) (coe v10)
                                            (coe v7))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'callR_1272 v12
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v13 v14 v15
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v16 v17 v18
                      -> coe
                           C_'8776'callR_1272
                           (\ v19 ->
                              coe
                                du_bind'45'BlR_1368 (coe v0) (coe v1) (coe v15 v19) (coe v18 v19)
                                (coe v4) (coe v5) (coe v12 v19) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'haltR_1278 -> coe C_'8776'haltR_1278
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.fmap-congR
d_fmap'45'congR_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny) ->
  T__'8776''91'_'93'__1218 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  T__'8776''91'_'93'__1218
d_fmap'45'congR_1414 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
                     v12 v13
  = du_fmap'45'congR_1414 v0 v1 v8 v9 v10 v11 v12 v13
du_fmap'45'congR_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny) ->
  T__'8776''91'_'93'__1218 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  T__'8776''91'_'93'__1218
du_fmap'45'congR_1414 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_'62''62''61''45'congR_1342 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
              (coe v4 v8)))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
              (coe v5 v8)))
      (coe v6)
      (coe (\ v8 v9 v10 -> coe du_ret'8776'R_1290 (coe v7 v8 v9 v10)))
-- Once.LinCore.Events.Bisimilarity.iter-congR
d_iter'45'congR_1446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
d_iter'45'congR_1446 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
                     v12 v13
  = du_iter'45'congR_1446 v0 v1 v8 v9 v10 v11 v12 v13
du_iter'45'congR_1446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
du_iter'45'congR_1446 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_constructor_1242
      (coe
         du_iter'45'BlR_1472 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.IR.Semantics.Iterative.d_force_16 (coe v4))
         (coe MAlonzo.Code.Once.IR.Semantics.Iterative.d_force_16 (coe v5))
         (coe v6) (coe d_blockR_1240 (coe v7)))
-- Once.LinCore.Events.Bisimilarity.iter-BlR
d_iter'45'BlR_1472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T_BlR_1226 -> T_BlR_1226
d_iter'45'BlR_1472 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11 v12
                   v13
  = du_iter'45'BlR_1472 v0 v1 v8 v9 v10 v11 v12 v13
du_iter'45'BlR_1472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T__'8776''91'_'93'__1218) ->
  T_BlR_1226 -> T_BlR_1226
du_iter'45'BlR_1472 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_'8776'retR_1254 v10
        -> case coe v4 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v11
               -> case coe v11 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v12
                      -> case coe v5 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v13
                             -> case coe v13 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v14
                                    -> case coe v10 of
                                         MAlonzo.Code.Data.Sum.Relation.Binary.Pointwise.C_inj'8321'_88 v17
                                           -> coe C_'8776'retR_1254 v17
                                         MAlonzo.Code.Data.Sum.Relation.Binary.Pointwise.C_inj'8322'_94 v17
                                           -> case coe v12 of
                                                MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v18
                                                  -> case coe v14 of
                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v19
                                                         -> coe
                                                              C_'8776'stepR_1260
                                                              (coe
                                                                 du_iter'45'congR_1446 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3)
                                                                 (coe v2 v18) (coe v3 v19) (coe v6)
                                                                 (coe v6 v18 v19 v17))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'stepR_1260 v10
        -> case coe v4 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v11
               -> case coe v11 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v12
                      -> case coe v5 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v13
                             -> case coe v13 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v14
                                    -> coe
                                         C_'8776'stepR_1260
                                         (coe
                                            du_iter'45'congR_1446 (coe v0) (coe v1) (coe v2)
                                            (coe v3) (coe v12) (coe v14) (coe v6) (coe v10))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'callR_1272 v12
        -> case coe v4 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v13 v14 v15
               -> case coe v5 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v16 v17 v18
                      -> coe
                           C_'8776'callR_1272
                           (\ v19 ->
                              coe
                                du_iter'45'BlR_1472 (coe v0) (coe v1) (coe v2) (coe v3)
                                (coe v15 v19) (coe v18 v19) (coe v6) (coe v12 v19))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'haltR_1278 -> coe C_'8776'haltR_1278
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈-≈R
d_'8776''45''8776'R_1510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834 ->
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
d_'8776''45''8776'R_1510 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_'8776''45''8776'R_1510 v0 v1 v5 v6 v7 v8 v9
du_'8776''45''8776'R_1510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776'__834 ->
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
du_'8776''45''8776'R_1510 v0 v1 v2 v3 v4 v5 v6
  = coe
      C_constructor_1242
      (coe
         du_Bl'45'BlR_1524 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v4))
         (coe d_block'8776'_848 (coe v5)) (coe d_blockR_1240 (coe v6)))
-- Once.LinCore.Events.Bisimilarity.Bl-BlR
d_Bl'45'BlR_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_Bl_838 -> T_BlR_1226 -> T_BlR_1226
d_Bl'45'BlR_1524 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_Bl'45'BlR_1524 v0 v1 v5 v6 v7 v8 v9
du_Bl'45'BlR_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_Bl_838 -> T_BlR_1226 -> T_BlR_1226
du_Bl'45'BlR_1524 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'8776'ret_856
        -> case coe v6 of
             C_'8776'retR_1254 v10 -> coe C_'8776'retR_1254 v10
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'step_862 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v10
               -> case coe v10 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v12
                             -> case coe v12 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v13
                                    -> case coe v6 of
                                         C_'8776'stepR_1260 v16
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v17
                                                  -> case coe v17 of
                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v18
                                                         -> coe
                                                              C_'8776'stepR_1260
                                                              (coe
                                                                 du_'8776''45''8776'R_1510 (coe v0)
                                                                 (coe v1) (coe v11) (coe v13)
                                                                 (coe v18) (coe v9) (coe v16))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'call_874 v11
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v12 v13 v14
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v15 v16 v17
                      -> case coe v6 of
                           C_'8776'callR_1272 v22
                             -> case coe v4 of
                                  MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v23 v24 v25
                                    -> coe
                                         C_'8776'callR_1272
                                         (\ v26 ->
                                            coe
                                              du_Bl'45'BlR_1524 (coe v0) (coe v1) (coe v14 v26)
                                              (coe v17 v26) (coe v25 v26) (coe v11 v26)
                                              (coe v22 v26))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'halt_880 -> coe seq (coe v6) (coe C_'8776'haltR_1278)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈R-≈
d_'8776'R'45''8776'_1554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776''91'_'93'__1218 ->
  T__'8776'__834 -> T__'8776''91'_'93'__1218
d_'8776'R'45''8776'_1554 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_'8776'R'45''8776'_1554 v0 v1 v5 v6 v7 v8 v9
du_'8776'R'45''8776'_1554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776''91'_'93'__1218 ->
  T__'8776'__834 -> T__'8776''91'_'93'__1218
du_'8776'R'45''8776'_1554 v0 v1 v2 v3 v4 v5 v6
  = coe
      C_constructor_1242
      (coe
         du_BlR'45'Bl_1568 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v4))
         (coe d_blockR_1240 (coe v5)) (coe d_block'8776'_848 (coe v6)))
-- Once.LinCore.Events.Bisimilarity.BlR-Bl
d_BlR'45'Bl_1568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_BlR_1226 -> T_Bl_838 -> T_BlR_1226
d_BlR'45'Bl_1568 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_BlR'45'Bl_1568 v0 v1 v5 v6 v7 v8 v9
du_BlR'45'Bl_1568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_BlR_1226 -> T_Bl_838 -> T_BlR_1226
du_BlR'45'Bl_1568 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'8776'retR_1254 v9 -> coe seq (coe v6) (coe C_'8776'retR_1254 v9)
      C_'8776'stepR_1260 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v10
               -> case coe v10 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v12
                             -> case coe v12 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v13
                                    -> case coe v6 of
                                         C_'8776'step_862 v16
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v17
                                                  -> case coe v17 of
                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v18
                                                         -> coe
                                                              C_'8776'stepR_1260
                                                              (coe
                                                                 du_'8776'R'45''8776'_1554 (coe v0)
                                                                 (coe v1) (coe v11) (coe v13)
                                                                 (coe v18) (coe v9) (coe v16))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'callR_1272 v11
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v12 v13 v14
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v15 v16 v17
                      -> case coe v6 of
                           C_'8776'call_874 v22
                             -> case coe v4 of
                                  MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v23 v24 v25
                                    -> coe
                                         C_'8776'callR_1272
                                         (\ v26 ->
                                            coe
                                              du_BlR'45'Bl_1568 (coe v0) (coe v1) (coe v14 v26)
                                              (coe v17 v26) (coe v25 v26) (coe v11 v26)
                                              (coe v22 v26))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'haltR_1278 -> coe seq (coe v6) (coe C_'8776'haltR_1278)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈R→≈
d_'8776'R'8594''8776'_1598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T__'8776''91'_'93'__1218 -> T__'8776'__834
d_'8776'R'8594''8776'_1598 v0 v1 ~v2 ~v3 v4 v5 ~v6 v7
  = du_'8776'R'8594''8776'_1598 v0 v1 v4 v5 v7
du_'8776'R'8594''8776'_1598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776''91'_'93'__1218 -> T__'8776'__834
du_'8776'R'8594''8776'_1598 v0 v1 v2 v3 v4
  = coe
      C_constructor_850
      (coe
         du_BlR'8594'Bl_1612 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe d_blockR_1240 (coe v4)))
-- Once.LinCore.Events.Bisimilarity.BlR→Bl
d_BlR'8594'Bl_1612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_BlR_1226 -> T_Bl_838
d_BlR'8594'Bl_1612 v0 v1 ~v2 ~v3 v4 v5 ~v6 v7
  = du_BlR'8594'Bl_1612 v0 v1 v4 v5 v7
du_BlR'8594'Bl_1612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_BlR_1226 -> T_Bl_838
du_BlR'8594'Bl_1612 v0 v1 v2 v3 v4
  = case coe v4 of
      C_'8776'retR_1254 v7 -> coe C_'8776'ret_856
      C_'8776'stepR_1260 v7
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v8
               -> case coe v8 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v10
                             -> case coe v10 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
                                    -> coe
                                         C_'8776'step_862
                                         (coe
                                            du_'8776'R'8594''8776'_1598 (coe v0) (coe v1) (coe v9)
                                            (coe v11) (coe v7))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'callR_1272 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v10 v11 v12
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v13 v14 v15
                      -> coe
                           C_'8776'call_874
                           (\ v16 ->
                              coe
                                du_BlR'8594'Bl_1612 (coe v0) (coe v1) (coe v12 v16) (coe v15 v16)
                                (coe v9 v16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'haltR_1278 -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈→≈R
d_'8776''8594''8776'R_1648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny) -> T__'8776'__834 -> T__'8776''91'_'93'__1218
d_'8776''8594''8776'R_1648 v0 v1 ~v2 ~v3 v4 v5 v6 v7
  = du_'8776''8594''8776'R_1648 v0 v1 v4 v5 v6 v7
du_'8776''8594''8776'R_1648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny -> AgdaAny) -> T__'8776'__834 -> T__'8776''91'_'93'__1218
du_'8776''8594''8776'R_1648 v0 v1 v2 v3 v4 v5
  = coe
      C_constructor_1242
      (coe
         du_Bl'8594'BlR_1660 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe v4) (coe d_block'8776'_848 (coe v5)))
-- Once.LinCore.Events.Bisimilarity.Bl→BlR
d_Bl'8594'BlR_1660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> AgdaAny) -> T_Bl_838 -> T_BlR_1226
d_Bl'8594'BlR_1660 v0 v1 ~v2 ~v3 v4 v5 v6 v7
  = du_Bl'8594'BlR_1660 v0 v1 v4 v5 v6 v7
du_Bl'8594'BlR_1660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> AgdaAny) -> T_Bl_838 -> T_BlR_1226
du_Bl'8594'BlR_1660 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_'8776'ret_856
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v7
               -> case coe v7 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v8
                      -> coe C_'8776'retR_1254 (coe v4 v8)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'step_862 v8
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v9
               -> case coe v9 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v10
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v11
                             -> case coe v11 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v12
                                    -> coe
                                         C_'8776'stepR_1260
                                         (coe
                                            du_'8776''8594''8776'R_1648 (coe v0) (coe v1) (coe v10)
                                            (coe v12) (coe v4) (coe v8))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'call_874 v10
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v11 v12 v13
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v14 v15 v16
                      -> coe
                           C_'8776'callR_1272
                           (\ v17 ->
                              coe
                                du_Bl'8594'BlR_1660 (coe v0) (coe v1) (coe v13 v17) (coe v16 v17)
                                (coe v4) (coe v10 v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'halt_880 -> coe C_'8776'haltR_1278
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.≈R-∘
d_'8776'R'45''8728'_1704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776''91'_'93'__1218 ->
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
d_'8776'R'45''8728'_1704 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11
  = du_'8776'R'45''8728'_1704 v0 v1 v7 v8 v9 v10 v11
du_'8776'R'45''8728'_1704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  T__'8776''91'_'93'__1218 ->
  T__'8776''91'_'93'__1218 -> T__'8776''91'_'93'__1218
du_'8776'R'45''8728'_1704 v0 v1 v2 v3 v4 v5 v6
  = coe
      C_constructor_1242
      (coe
         du_BlR'45''8728'_1728 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v4))
         (coe d_blockR_1240 (coe v5)) (coe d_blockR_1240 (coe v6)))
-- Once.LinCore.Events.Bisimilarity.BlR-∘
d_BlR'45''8728'_1728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_BlR_1226 -> T_BlR_1226 -> T_BlR_1226
d_BlR'45''8728'_1728 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11
  = du_BlR'45''8728'_1728 v0 v1 v7 v8 v9 v10 v11
du_BlR'45''8728'_1728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_BlR_1226 -> T_BlR_1226 -> T_BlR_1226
du_BlR'45''8728'_1728 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'8776'retR_1254 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v10
               -> case coe v10 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v11
                      -> case coe v6 of
                           C_'8776'retR_1254 v14
                             -> coe
                                  C_'8776'retR_1254
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v11)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                        (coe v14)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'stepR_1260 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v10
               -> case coe v10 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
                      -> case coe v3 of
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v12
                             -> case coe v12 of
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v13
                                    -> case coe v6 of
                                         C_'8776'stepR_1260 v16
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v17
                                                  -> case coe v17 of
                                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v18
                                                         -> coe
                                                              C_'8776'stepR_1260
                                                              (coe
                                                                 du_'8776'R'45''8728'_1704 (coe v0)
                                                                 (coe v1) (coe v11) (coe v13)
                                                                 (coe v18) (coe v9) (coe v16))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'callR_1272 v11
        -> case coe v2 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v12 v13 v14
               -> case coe v3 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v15 v16 v17
                      -> case coe v6 of
                           C_'8776'callR_1272 v22
                             -> case coe v4 of
                                  MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v23 v24 v25
                                    -> coe
                                         C_'8776'callR_1272
                                         (\ v26 ->
                                            coe
                                              du_BlR'45''8728'_1728 (coe v0) (coe v1) (coe v14 v26)
                                              (coe v17 v26) (coe v25 v26) (coe v11 v26)
                                              (coe v22 v26))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8776'haltR_1278 -> coe seq (coe v6) (coe C_'8776'haltR_1278)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.TR
d_TR_1754 a0 a1 a2 a3 a4 a5 a6 = ()
data T_TR_1754
  = C_tret_1766 AgdaAny | C_tcall_1778 (AgdaAny -> T_TR_1754) |
    C_thalt_1784
-- Once.LinCore.Events.Bisimilarity.TR-bind
d_TR'45'bind_1810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  T_TR_1754 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T_TR_1754) -> T_TR_1754
d_TR'45'bind_1810 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 ~v10 ~v11
                  v12 v13
  = du_TR'45'bind_1810 v8 v9 v12 v13
du_TR'45'bind_1810 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_TR_1754 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> T_TR_1754) -> T_TR_1754
du_TR'45'bind_1810 v0 v1 v2 v3
  = case coe v2 of
      C_tret_1766 v6
        -> case coe v0 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v7
               -> case coe v1 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v8
                      -> coe v3 v7 v8 v6
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_tcall_1778 v8
        -> case coe v0 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v9 v10 v11
               -> case coe v1 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v12 v13 v14
                      -> coe
                           C_tcall_1778
                           (\ v15 ->
                              coe
                                du_TR'45'bind_1810 (coe v11 v15) (coe v14 v15) (coe v8 v15)
                                (coe v3))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_thalt_1784 -> coe C_thalt_1784
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.emb-TR
d_emb'45'TR_1834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_TR_1754 -> T__'8776''91'_'93'__1218
d_emb'45'TR_1834 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_emb'45'TR_1834 v5 v6 v7
du_emb'45'TR_1834 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_TR_1754 -> T__'8776''91'_'93'__1218
du_emb'45'TR_1834 v0 v1 v2
  = coe
      C_constructor_1242
      (coe du_embB'45'TR_1852 (coe v0) (coe v1) (coe v2))
-- Once.LinCore.Events.Bisimilarity._.embB-TR
d_embB'45'TR_1852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_TR_1754 ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_TR_1754 -> T_BlR_1226
d_embB'45'TR_1852 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                  v12 v13
  = du_embB'45'TR_1852 v11 v12 v13
du_embB'45'TR_1852 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_TR_1754 -> T_BlR_1226
du_embB'45'TR_1852 v0 v1 v2
  = case coe v2 of
      C_tret_1766 v5 -> coe C_'8776'retR_1254 v5
      C_tcall_1778 v7
        -> case coe v0 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v8 v9 v10
               -> case coe v1 of
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v11 v12 v13
                      -> coe
                           C_'8776'callR_1272
                           (\ v14 ->
                              coe du_embB'45'TR_1852 (coe v10 v14) (coe v13 v14) (coe v7 v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_thalt_1784 -> coe C_'8776'haltR_1278
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.TR-emb
d_TR'45'emb_1868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T__'8776''91'_'93'__1218 -> T_TR_1754
d_TR'45'emb_1868 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_TR'45'emb_1868 v4 v5 v6
du_TR'45'emb_1868 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T__'8776''91'_'93'__1218 -> T_TR_1754
du_TR'45'emb_1868 v0 v1 v2
  = coe du_go_1888 (coe v0) (coe v1) (coe d_blockR_1240 (coe v2))
-- Once.LinCore.Events.Bisimilarity._.go
d_go_1888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T__'8776''91'_'93'__1218 ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_BlR_1226 -> T_TR_1754
d_go_1888 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_go_1888 v9 v10 v11
du_go_1888 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  T_BlR_1226 -> T_TR_1754
du_go_1888 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v3
        -> coe
             seq (coe v1)
             (case coe v2 of
                C_'8776'retR_1254 v6 -> coe C_tret_1766 v6
                _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v3 v4 v5
        -> case coe v1 of
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v6 v7 v8
               -> case coe v2 of
                    C_'8776'callR_1272 v13
                      -> coe
                           C_tcall_1778
                           (\ v14 -> coe du_go_1888 (coe v5 v14) (coe v8 v14) (coe v13 v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v3 v4
        -> coe seq (coe v1) (coe seq (coe v2) (coe C_thalt_1784))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.ret-bind
d_ret'45'bind_1976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  AgdaAny ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776'__834
d_ret'45'bind_1976 v0 v1 ~v2 ~v3 v4 v5
  = du_ret'45'bind_1976 v0 v1 v4 v5
du_ret'45'bind_1976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  AgdaAny ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776'__834
du_ret'45'bind_1976 v0 v1 v2 v3
  = coe
      C_constructor_850
      (coe
         du_Bl'45'refl_892 (coe v0) (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3 v2)))
-- Once.LinCore.Events.Bisimilarity.bind-assoc
d_bind'45'assoc_1996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776'__834
d_bind'45'assoc_1996 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bind'45'assoc_1996 v0 v1 v5 v6 v7
du_bind'45'assoc_1996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T__'8776'__834
du_bind'45'assoc_1996 v0 v1 v2 v3 v4
  = coe
      C_constructor_850
      (coe
         du_assocB_2012 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v2))
         (coe v3) (coe v4))
-- Once.LinCore.Events.Bisimilarity.assocB
d_assocB_2012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T_Bl_838
d_assocB_2012 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_assocB_2012 v0 v1 v5 v6 v7
du_assocB_2012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  T_Bl_838
du_assocB_2012 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v5
        -> case coe v5 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6
               -> coe
                    du_Bl'45'refl_892 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Once.IR.Semantics.Iterative.du_bindBlock_36
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_block_70 (coe v3 v6))
                       (coe v4))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
               -> coe
                    C_'8776'step_862
                    (coe
                       du_bind'45'assoc_1996 (coe v0) (coe v1) (coe v6) (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v5 v6 v7
        -> coe
             C_'8776'call_874
             (\ v8 ->
                coe du_assocB_2012 (coe v0) (coe v1) (coe v7 v8) (coe v3) (coe v4))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v5 v6
        -> coe C_'8776'halt_880
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.own-≈
d_own'45''8776'_2070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  AgdaAny -> AgdaAny -> T__'8776'__834
d_own'45''8776'_2070 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v8 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'bg_2100
        -> coe
             du_pair'45'drop_1110 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                (coe v9) (coe v10))
             (coe
                (\ v15 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v15)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                   (coe v6))
                (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'ev_2108
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    du_'8776''45'refl_886 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                       (coe v1) (coe v2) (coe v3)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v15)
                             (coe v5) (coe v6))
                          (coe v5))
                       (coe v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v15)
                             (coe v5) (coe v6))
                          (coe v5) (coe v6)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'ev_2108))
                       (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v10)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fst_2120 v16
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v23
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v24 v25
                             -> coe
                                  du_'8776''45'blk_978
                                  (coe
                                     d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v17) (coe v5) (coe v6) (coe v23) (coe v16) (coe v24)
                                     (coe v10))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'snd_2132 v16
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v23
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v24 v25
                             -> coe
                                  du_'8776''45'blk_978
                                  (coe
                                     d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v18) (coe v5) (coe v6) (coe v23) (coe v16) (coe v25)
                                     (coe v10))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'split_2148 v18 v19
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v23 v26 v27
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v32
                             -> case coe v27 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v37
                                    -> case coe v9 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v38 v39
                                           -> coe
                                                du_'8776''45'blk_978
                                                (coe
                                                   du_'8776''45'trans_944 (coe v0) (coe v1)
                                                   (coe
                                                      MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                      (coe
                                                         MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                            (coe v0) (coe v1) (coe v2) (coe v3)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                               (coe v21) (coe v5))
                                                            (coe v23)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                               (coe v21) (coe v5) (coe v23)
                                                               (coe v37) (coe v19))
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                               (coe v39) (coe v10)))
                                                         (coe
                                                            (\ v40 ->
                                                               coe
                                                                 MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                    (coe v38) (coe v40)))))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                         (coe v0) (coe v1) (coe v2) (coe v3)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                            (coe v20) (coe v23))
                                                         (coe v6)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                            (coe v20) (coe v23) (coe v6) (coe v32)
                                                            (coe v18))
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                                   (coe
                                                      MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                         (coe v0) (coe v1) (coe v2) (coe v3)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                            (coe v21) (coe v5))
                                                         (coe v23)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                            (coe v21) (coe v5) (coe v23) (coe v37)
                                                            (coe v19))
                                                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                            (coe v39) (coe v10)))
                                                      (coe
                                                         (\ v40 ->
                                                            coe
                                                              MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                              (coe
                                                                 MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                    (coe v38) (coe v40)))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                 (coe v0) (coe v1) (coe v2) (coe v3)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                    (coe v20) (coe v23))
                                                                 (coe v6)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                    (coe v20) (coe v23) (coe v6)
                                                                    (coe v32) (coe v18))
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                                      (coe v5) (coe v6)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                         v23
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                                                            v32)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                            v37))
                                                      (coe v9) (coe v10))
                                                   (coe
                                                      du_bind'45'assoc_1996 (coe v0) (coe v1)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                         (coe v0) (coe v1) (coe v2) (coe v3)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                            (coe v21) (coe v5))
                                                         (coe v23)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                            (coe v21) (coe v5) (coe v23) (coe v37)
                                                            (coe v19))
                                                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                            (coe v39) (coe v10)))
                                                      (coe
                                                         (\ v40 ->
                                                            coe
                                                              MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                 (coe v38) (coe v40))))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                         (coe v0) (coe v1) (coe v2) (coe v3)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                            (coe v20) (coe v23))
                                                         (coe v6)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                            (coe v20) (coe v23) (coe v6) (coe v32)
                                                            (coe v18))
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                                   (coe
                                                      du_'62''62''61''45'cong_1002 (coe v0) (coe v1)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                         (coe v0) (coe v1) (coe v2) (coe v3)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                            (coe v21) (coe v5))
                                                         (coe v23)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                            (coe v21) (coe v5) (coe v23) (coe v37)
                                                            (coe v19))
                                                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                            (coe v39) (coe v10)))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                         (coe v0) (coe v1) (coe v2) (coe v3)
                                                         (coe v4) (coe v5) (coe v23)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                            v37)
                                                         (coe v9) (coe v10))
                                                      (coe
                                                         (\ v40 ->
                                                            coe
                                                              MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                              (coe
                                                                 MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                    (coe v38) (coe v40)))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                 (coe v0) (coe v1) (coe v2) (coe v3)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                    (coe v20) (coe v23))
                                                                 (coe v6)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                    (coe v20) (coe v23) (coe v6)
                                                                    (coe v32) (coe v18))
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                         (coe v0) (coe v1) (coe v2) (coe v3)
                                                         (coe v4) (coe v23) (coe v6)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                                                            v32)
                                                         (coe v9))
                                                      (coe
                                                         d_own'45''8776'_2070 (coe v0) (coe v1)
                                                         (coe v2) (coe v3) (coe v21) (coe v5)
                                                         (coe v23) (coe v37) (coe v19) (coe v39)
                                                         (coe v10))
                                                      (coe
                                                         (\ v40 ->
                                                            coe
                                                              du_'8776''45'trans_944 (coe v0)
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                 (coe
                                                                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                                    (coe
                                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                       (coe v38) (coe v40)))
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                    (coe v0) (coe v1) (coe v2)
                                                                    (coe v3)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                       (coe v20) (coe v23))
                                                                    (coe v6)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                       (coe v20) (coe v23) (coe v6)
                                                                       (coe v32) (coe v18))
                                                                    (coe
                                                                       MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                 (coe v0) (coe v1) (coe v2) (coe v3)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                    (coe v20) (coe v23))
                                                                 (coe v6)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                    (coe v20) (coe v23) (coe v6)
                                                                    (coe v32) (coe v18))
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                    (coe v38) (coe v40)))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                 (coe v0) (coe v1) (coe v2) (coe v3)
                                                                 (coe v4) (coe v23) (coe v6)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                                                                    v32)
                                                                 (coe v9) (coe v40))
                                                              (coe
                                                                 du_ret'45'bind_1976 (coe v0)
                                                                 (coe v1)
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                    (coe v38) (coe v40))
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                    (coe v0) (coe v1) (coe v2)
                                                                    (coe v3)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                       (coe v20) (coe v23))
                                                                    (coe v6)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                       (coe v20) (coe v23) (coe v6)
                                                                       (coe v32) (coe v18))
                                                                    (coe
                                                                       MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                                              (coe
                                                                 d_own'45''8776'_2070 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3)
                                                                 (coe v20) (coe v23) (coe v6)
                                                                 (coe v32) (coe v18) (coe v38)
                                                                 (coe v40))))))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'case_2162 v17 v18
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v19 v20
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v25 v26
                      -> case coe v10 of
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v27
                             -> coe
                                  du_'8776''45'blk_978
                                  (coe
                                     d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v19) (coe v6) (coe v25) (coe v17) (coe v9)
                                     (coe v27))
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v27
                             -> coe
                                  du_'8776''45'blk_978
                                  (coe
                                     d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v20) (coe v6) (coe v26) (coe v18) (coe v9)
                                     (coe v27))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fork_2184 v21 v22
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v23 v24
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v25 v26
                      -> case coe v7 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v28 v31 v32
                             -> case coe v28 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v33 v34
                                    -> case coe v31 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v40 v41
                                           -> case coe v40 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v46
                                                  -> case coe v41 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v51
                                                         -> case coe v9 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                                                -> coe
                                                                     du_'8776''45'trans_944 (coe v0)
                                                                     (coe v1)
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                           (coe v4) (coe v5))
                                                                        (coe v6)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                           (coe v4) (coe v5)
                                                                           (coe v6)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                              v28
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                                                                                    v46)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                                                    v51))
                                                                              v32)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fork_2184
                                                                              v21 v22))
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                           (coe v9) (coe v10)))
                                                                     (coe
                                                                        MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                           (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe v4) (coe v5))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe v4) (coe v28))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                                                 v32))
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                              (coe v9) (coe v10)))
                                                                        (coe
                                                                           (\ v54 ->
                                                                              coe
                                                                                MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                   (coe v0) (coe v1)
                                                                                   (coe v2) (coe v3)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                      (coe v4)
                                                                                      (coe v28))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe v23)
                                                                                         (coe v33))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe v24)
                                                                                         (coe v34)))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe v23)
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v33)
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                               (coe
                                                                                                  v24)
                                                                                               (coe
                                                                                                  v34))))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                               (coe
                                                                                                  v24)
                                                                                               (coe
                                                                                                  v28)))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                     (coe
                                                                                                        v33)
                                                                                                     (coe
                                                                                                        v24))
                                                                                                  (coe
                                                                                                     v34))
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                        (coe
                                                                                                           v24)
                                                                                                        (coe
                                                                                                           v33))
                                                                                                     (coe
                                                                                                        v34))
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912))))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)))
                                                                                   (coe
                                                                                      MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                   (coe v54))
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                   (coe v0) (coe v1)
                                                                                   (coe v2) (coe v3)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe v23)
                                                                                         (coe v33))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe v24)
                                                                                         (coe v34)))
                                                                                   (coe v6)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                         (coe v23)
                                                                                         (coe v33)
                                                                                         (coe v25)
                                                                                         (coe v46)
                                                                                         (coe v21))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                         (coe v24)
                                                                                         (coe v34)
                                                                                         (coe v26)
                                                                                         (coe v51)
                                                                                         (coe v22)))
                                                                                   (coe
                                                                                      MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                           v28
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                                                                                 v46)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                                                 v51))
                                                                           v32)
                                                                        (coe v9) (coe v10))
                                                                     (coe
                                                                        du_bind'45'assoc_1996
                                                                        (coe v0) (coe v1)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                           (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe v4) (coe v5))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe v4) (coe v28))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                                                 v32))
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                              (coe v9) (coe v10)))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                           (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe v4) (coe v28))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                 (coe v23)
                                                                                 (coe v33))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                 (coe v24)
                                                                                 (coe v34)))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                 (coe v23)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                    (coe v33)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                       (coe v24)
                                                                                       (coe v34))))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                    (coe v23)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                       (coe v24)
                                                                                       (coe v28)))
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                             (coe
                                                                                                v33)
                                                                                             (coe
                                                                                                v24))
                                                                                          (coe v34))
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                (coe
                                                                                                   v24)
                                                                                                (coe
                                                                                                   v33))
                                                                                             (coe
                                                                                                v34))
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912))))
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)))
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                           (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                 (coe v23)
                                                                                 (coe v33))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                 (coe v24)
                                                                                 (coe v34)))
                                                                           (coe v6)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                 (coe v23) (coe v33)
                                                                                 (coe v25) (coe v46)
                                                                                 (coe v21))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                 (coe v24) (coe v34)
                                                                                 (coe v26) (coe v51)
                                                                                 (coe v22)))
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                                                     (coe
                                                                        du_'8776''45'trans_944
                                                                        (coe v0) (coe v1)
                                                                        (coe
                                                                           MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                 (coe v4) (coe v5))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                 (coe v4) (coe v28))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                                                    v32))
                                                                              (coe
                                                                                 MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                              (coe
                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                 (coe v9)
                                                                                 (coe v10)))
                                                                           (coe
                                                                              (\ v54 ->
                                                                                 coe
                                                                                   MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe v4)
                                                                                         (coe v28))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               v33))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v24)
                                                                                            (coe
                                                                                               v34)))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                               (coe
                                                                                                  v33)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                  (coe
                                                                                                     v24)
                                                                                                  (coe
                                                                                                     v34))))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                               (coe
                                                                                                  v23)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                  (coe
                                                                                                     v24)
                                                                                                  (coe
                                                                                                     v28)))
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                        (coe
                                                                                                           v33)
                                                                                                        (coe
                                                                                                           v24))
                                                                                                     (coe
                                                                                                        v34))
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                           (coe
                                                                                                              v24)
                                                                                                           (coe
                                                                                                              v33))
                                                                                                        (coe
                                                                                                           v34))
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912))))
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)))
                                                                                      (coe
                                                                                         MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                      (coe v54))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               v33))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v24)
                                                                                            (coe
                                                                                               v34)))
                                                                                      (coe v6)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               v33)
                                                                                            (coe
                                                                                               v25)
                                                                                            (coe
                                                                                               v46)
                                                                                            (coe
                                                                                               v21))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                            (coe
                                                                                               v24)
                                                                                            (coe
                                                                                               v34)
                                                                                            (coe
                                                                                               v26)
                                                                                            (coe
                                                                                               v51)
                                                                                            (coe
                                                                                               v22)))
                                                                                      (coe
                                                                                         MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))
                                                                        (coe
                                                                           MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v4) (coe v5)
                                                                              (coe v28) (coe v32)
                                                                              (coe v9) (coe v10))
                                                                           (coe
                                                                              (\ v54 ->
                                                                                 coe
                                                                                   MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                                                      (coe
                                                                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                         (coe v9)
                                                                                         (coe v54)))
                                                                                   (coe
                                                                                      (\ v55 ->
                                                                                         coe
                                                                                           MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                              (coe
                                                                                                 v0)
                                                                                              (coe
                                                                                                 v1)
                                                                                              (coe
                                                                                                 v2)
                                                                                              (coe
                                                                                                 v3)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                 (coe
                                                                                                    v4)
                                                                                                 (coe
                                                                                                    v28))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       v33))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v24)
                                                                                                    (coe
                                                                                                       v34)))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                       (coe
                                                                                                          v33)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                          (coe
                                                                                                             v24)
                                                                                                          (coe
                                                                                                             v34))))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                       (coe
                                                                                                          v23)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                          (coe
                                                                                                             v24)
                                                                                                          (coe
                                                                                                             v28)))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   v33)
                                                                                                                (coe
                                                                                                                   v24))
                                                                                                             (coe
                                                                                                                v34))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      v24)
                                                                                                                   (coe
                                                                                                                      v33))
                                                                                                                (coe
                                                                                                                   v34))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912))))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                              (coe
                                                                                                 v55))
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                              (coe
                                                                                                 v0)
                                                                                              (coe
                                                                                                 v1)
                                                                                              (coe
                                                                                                 v2)
                                                                                              (coe
                                                                                                 v3)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       v33))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v24)
                                                                                                    (coe
                                                                                                       v34)))
                                                                                              (coe
                                                                                                 v6)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       v33)
                                                                                                    (coe
                                                                                                       v25)
                                                                                                    (coe
                                                                                                       v46)
                                                                                                    (coe
                                                                                                       v21))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                                    (coe
                                                                                                       v24)
                                                                                                    (coe
                                                                                                       v34)
                                                                                                    (coe
                                                                                                       v26)
                                                                                                    (coe
                                                                                                       v51)
                                                                                                    (coe
                                                                                                       v22)))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                           (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)
                                                                           (coe v4) (coe v5)
                                                                           (coe v6)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                              v28
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                                                                                    v46)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                                                    v51))
                                                                              v32)
                                                                           (coe v9) (coe v10))
                                                                        (coe
                                                                           du_bind'45'assoc_1996
                                                                           (coe v0) (coe v1)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v4) (coe v5)
                                                                              (coe v28) (coe v32)
                                                                              (coe v9) (coe v10))
                                                                           (coe
                                                                              (\ v54 ->
                                                                                 coe
                                                                                   MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                                                   (coe
                                                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                      (coe v9)
                                                                                      (coe v54))))
                                                                           (coe
                                                                              (\ v54 ->
                                                                                 coe
                                                                                   MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe v4)
                                                                                         (coe v28))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               v33))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v24)
                                                                                            (coe
                                                                                               v34)))
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                               (coe
                                                                                                  v33)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                  (coe
                                                                                                     v24)
                                                                                                  (coe
                                                                                                     v34))))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                               (coe
                                                                                                  v23)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                  (coe
                                                                                                     v24)
                                                                                                  (coe
                                                                                                     v28)))
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                        (coe
                                                                                                           v33)
                                                                                                        (coe
                                                                                                           v24))
                                                                                                     (coe
                                                                                                        v34))
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                           (coe
                                                                                                              v24)
                                                                                                           (coe
                                                                                                              v33))
                                                                                                        (coe
                                                                                                           v34))
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912))))
                                                                                            (coe
                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)))
                                                                                      (coe
                                                                                         MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                      (coe v54))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               v33))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                            (coe
                                                                                               v24)
                                                                                            (coe
                                                                                               v34)))
                                                                                      (coe v6)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                            (coe
                                                                                               v23)
                                                                                            (coe
                                                                                               v33)
                                                                                            (coe
                                                                                               v25)
                                                                                            (coe
                                                                                               v46)
                                                                                            (coe
                                                                                               v21))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                            (coe
                                                                                               v24)
                                                                                            (coe
                                                                                               v34)
                                                                                            (coe
                                                                                               v26)
                                                                                            (coe
                                                                                               v51)
                                                                                            (coe
                                                                                               v22)))
                                                                                      (coe
                                                                                         MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))
                                                                        (coe
                                                                           du_'62''62''61''45'cong_1002
                                                                           (coe v0) (coe v1)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v4) (coe v5)
                                                                              (coe v28) (coe v32)
                                                                              (coe v9) (coe v10))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v4) (coe v5)
                                                                              (coe v28) (coe v32)
                                                                              (coe v9) (coe v10))
                                                                           (coe
                                                                              (\ v54 ->
                                                                                 coe
                                                                                   MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                                                                      (coe
                                                                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                         (coe v9)
                                                                                         (coe v54)))
                                                                                   (coe
                                                                                      (\ v55 ->
                                                                                         coe
                                                                                           MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                              (coe
                                                                                                 v0)
                                                                                              (coe
                                                                                                 v1)
                                                                                              (coe
                                                                                                 v2)
                                                                                              (coe
                                                                                                 v3)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                 (coe
                                                                                                    v4)
                                                                                                 (coe
                                                                                                    v28))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       v33))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v24)
                                                                                                    (coe
                                                                                                       v34)))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                       (coe
                                                                                                          v33)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                          (coe
                                                                                                             v24)
                                                                                                          (coe
                                                                                                             v34))))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                       (coe
                                                                                                          v23)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                          (coe
                                                                                                             v24)
                                                                                                          (coe
                                                                                                             v28)))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   v33)
                                                                                                                (coe
                                                                                                                   v24))
                                                                                                             (coe
                                                                                                                v34))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      v24)
                                                                                                                   (coe
                                                                                                                      v33))
                                                                                                                (coe
                                                                                                                   v34))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912))))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                              (coe
                                                                                                 v55))
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                              (coe
                                                                                                 v0)
                                                                                              (coe
                                                                                                 v1)
                                                                                              (coe
                                                                                                 v2)
                                                                                              (coe
                                                                                                 v3)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       v33))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       v24)
                                                                                                    (coe
                                                                                                       v34)))
                                                                                              (coe
                                                                                                 v6)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       v33)
                                                                                                    (coe
                                                                                                       v25)
                                                                                                    (coe
                                                                                                       v46)
                                                                                                    (coe
                                                                                                       v21))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                                                                    (coe
                                                                                                       v24)
                                                                                                    (coe
                                                                                                       v34)
                                                                                                    (coe
                                                                                                       v26)
                                                                                                    (coe
                                                                                                       v51)
                                                                                                    (coe
                                                                                                       v22)))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))))))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v4) (coe v28)
                                                                              (coe v6)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                                                                                    v46)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                                                                                    v51))
                                                                              (coe v9))
                                                                           (coe
                                                                              du_'8776''45'refl_886
                                                                              (coe v0) (coe v1)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                                                                 (coe v0) (coe v1)
                                                                                 (coe v2) (coe v3)
                                                                                 (coe v4) (coe v5)
                                                                                 (coe v28) (coe v32)
                                                                                 (coe v9)
                                                                                 (coe v10)))
                                                                           (coe
                                                                              du_'46'extendedlambda0_2166
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v23) (coe v24)
                                                                              (coe v33) (coe v34)
                                                                              (coe v25) (coe v26)
                                                                              (coe v46) (coe v51)
                                                                              (coe v21) (coe v22)
                                                                              (coe v52) (coe v53))))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'lift_2198 v17
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
               -> case coe v22 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v27
                      -> coe
                           du_'62''62''61''45'cong_1002 (coe v0) (coe v1)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                              (coe v1) (coe v2) (coe v3)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                                 (coe v5))
                              (coe v19)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248 (coe v4)
                                 (coe v5) (coe v19) (coe v23) (coe v17))
                              (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v10)))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                              (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v19) (coe v23)
                              (coe v9) (coe v10))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                              (coe v1) (coe v2) (coe v3)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v19)
                              (coe v6)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v27)
                              (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                              (coe v1) (coe v2) (coe v3) (coe v4) (coe v19) (coe v6)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v27)
                              (coe v9))
                           (coe
                              d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v19) (coe v23) (coe v17) (coe v9) (coe v10))
                           (coe
                              (\ v28 ->
                                 coe
                                   du_'8776''45'refl_886 (coe v0) (coe v1)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                      (coe v1) (coe v2) (coe v3)
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe v19) (coe v6)
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v27)
                                      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v28))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'pre_2212 v17
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
               -> case coe v23 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v27
                      -> coe
                           du_'8776''45'blk_978
                           (coe
                              du_'8776''45'trans_944 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                 (coe
                                    MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                       (coe v0) (coe v1) (coe v2) (coe v3)
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                       (coe v5) (coe v19) (coe v27)
                                       (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v10))
                                    (coe
                                       (\ v28 ->
                                          coe
                                            MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                               (coe v28)))))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                    (coe v1) (coe v2) (coe v3)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                       (coe v4) (coe v19))
                                    (coe v6)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248 (coe v4)
                                       (coe v19) (coe v6) (coe v22) (coe v17))
                                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                              (coe
                                 MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                    (coe v1) (coe v2) (coe v3)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5)
                                    (coe v19) (coe v27) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                    (coe v10))
                                 (coe
                                    (\ v28 ->
                                       coe
                                         MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                         (coe
                                            MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                               (coe v28)))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                            (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v4) (coe v19))
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                               (coe v4) (coe v19) (coe v6) (coe v22) (coe v17))
                                            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v27))
                                 (coe v9) (coe v10))
                              (coe
                                 du_bind'45'assoc_1996 (coe v0) (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                    (coe v1) (coe v2) (coe v3)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5)
                                    (coe v19) (coe v27) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                    (coe v10))
                                 (coe
                                    (\ v28 ->
                                       coe
                                         MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                            (coe v28))))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                    (coe v1) (coe v2) (coe v3)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                       (coe v4) (coe v19))
                                    (coe v6)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248 (coe v4)
                                       (coe v19) (coe v6) (coe v22) (coe v17))
                                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                              (coe
                                 du_'62''62''61''45'cong_1002 (coe v0) (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                    (coe v1) (coe v2) (coe v3)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5)
                                    (coe v19) (coe v27) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                    (coe v10))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                    (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v19)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v27)
                                    (coe v9) (coe v10))
                                 (coe
                                    (\ v28 ->
                                       coe
                                         MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                         (coe
                                            MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                               (coe v28)))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                            (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v4) (coe v19))
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                               (coe v4) (coe v19) (coe v6) (coe v22) (coe v17))
                                            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                                    (coe v1) (coe v2) (coe v3) (coe v4) (coe v19) (coe v6) (coe v22)
                                    (coe v9))
                                 (coe
                                    du_'8776''45'refl_886 (coe v0) (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                       (coe v0) (coe v1) (coe v2) (coe v3)
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                       (coe v5) (coe v19) (coe v27)
                                       (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v10)))
                                 (coe
                                    (\ v28 ->
                                       coe
                                         du_'8776''45'trans_944 (coe v0) (coe v1)
                                         (coe
                                            MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                            (coe
                                               MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                  (coe v9) (coe v28)))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                               (coe v0) (coe v1) (coe v2) (coe v3)
                                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                  (coe v4) (coe v19))
                                               (coe v6)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                  (coe v4) (coe v19) (coe v6) (coe v22) (coe v17))
                                               (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                            (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v4) (coe v19))
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                               (coe v4) (coe v19) (coe v6) (coe v22) (coe v17))
                                            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                               (coe v28)))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v19)
                                            (coe v6) (coe v22) (coe v9) (coe v28))
                                         (coe
                                            du_ret'45'bind_1976 (coe v0) (coe v1)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                               (coe v28))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016
                                               (coe v0) (coe v1) (coe v2) (coe v3)
                                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                  (coe v4) (coe v19))
                                               (coe v6)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248
                                                  (coe v4) (coe v19) (coe v6) (coe v22) (coe v17))
                                               (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                         (coe
                                            d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v19) (coe v6) (coe v22) (coe v17) (coe v9)
                                            (coe v28))))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity..extendedlambda0
d_'46'extendedlambda0_2166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T__'8776'__834
d_'46'extendedlambda0_2166 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11
                           v12 ~v13 v14 v15 v16 v17 ~v18 v19
  = du_'46'extendedlambda0_2166
      v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15 v16 v17 v19
du_'46'extendedlambda0_2166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T__'8776'__834
du_'46'extendedlambda0_2166 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
                            v12 v13 v14 v15 v16
  = case coe v16 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
        -> coe
             du_'8776''45'blk_978
             (coe
                du_'62''62''61''45'cong_1002 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                   (coe v1) (coe v2) (coe v3)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                      (coe v6))
                   (coe v8)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248 (coe v4)
                      (coe v6) (coe v8) (coe v10) (coe v12))
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v17)))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                   (coe v1) (coe v2) (coe v3)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                      (coe v5))
                   (coe v6) (coe v8)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v10)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v15))
                   (coe v17))
                (coe
                   (\ v19 ->
                      coe
                        MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                        (coe
                           (\ v20 ->
                              coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v19) (coe v20)))
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                           (coe v1) (coe v2) (coe v3)
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                              (coe v7))
                           (coe v9)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248 (coe v5)
                              (coe v7) (coe v9) (coe v11) (coe v13))
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v15) (coe v18)))))
                (coe
                   (\ v19 ->
                      coe
                        MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                        (coe
                           (\ v20 ->
                              coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v19) (coe v20)))
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                           (coe v1) (coe v2) (coe v3)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                              (coe v5))
                           (coe v7) (coe v9)
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v15))
                           (coe v18))))
                (coe
                   d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6) (coe v8) (coe v10) (coe v12) (coe v14) (coe v17))
                (coe
                   (\ v19 ->
                      coe
                        du_'62''62''61''45'cong_1002 (coe v0) (coe v1)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                           (coe v1) (coe v2) (coe v3)
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                              (coe v7))
                           (coe v9)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2248 (coe v5)
                              (coe v7) (coe v9) (coe v11) (coe v13))
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v15) (coe v18)))
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Meaning.d_L'7580'_1016 (coe v0)
                           (coe v1) (coe v2) (coe v3)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                              (coe v5))
                           (coe v7) (coe v9)
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v15))
                           (coe v18))
                        (coe
                           (\ v20 ->
                              coe
                                MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v19)
                                   (coe v20))))
                        (coe
                           (\ v20 ->
                              coe
                                MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v19)
                                   (coe v20))))
                        (coe
                           d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                           (coe v7) (coe v9) (coe v11) (coe v13) (coe v15) (coe v18))
                        (coe
                           (\ v20 ->
                              coe
                                du_'8776''45'refl_886 (coe v0) (coe v1)
                                (coe
                                   MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v19)
                                      (coe v20))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Bisimilarity.ownω-≈
d_ownω'45''8776'_2214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> AgdaAny -> T__'8776'__834
d_ownω'45''8776'_2214 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      d_own'45''8776'_2070 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownOf_2424 (coe v0)
         (coe v2) (coe v4) (coe v5) (coe v6) (coe v7))
      (coe v8) (coe v9)
